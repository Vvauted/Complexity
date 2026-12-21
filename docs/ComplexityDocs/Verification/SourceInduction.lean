/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax

/-!
# Induct on a successful source call

[Opening one call](ComplexityDocs/Verification/SourceTrace.html) ·
[Measuring recursive calls](ComplexityDocs/Verification/RecursiveCalls.html)

Start a counter at 4 and collect three increments. The counter ends at 7
and the function returns `5 + 6 + 7`. We will prove those two facts for
any starting value and count, using the same successful source equation.

Read `Counter.collect xs n h = Part.some (.ok v, f)` as an invocation
starting in heap `h` that returns `v` in heap `f`. In a goal about that
invocation, `induction success using Counter.collect.induct_eval` asks Lean
to infer the property to prove (the motive) from the goal.

If the next proof needs a callee contract, use
`induction success using Counter.collect.induct_cert` instead. The root
is still a successful equation. The handler for a reached call now gets a
[`CallEvidence`](##Complexity.Language.Verification.CallEvidence) indexed by the actual
arguments, entry heap, returned value and final heap. In the recursive
case below, the helper certificate starts at `mid`, the recursive call's
output heap. A contract about the old heap needs a separate argument
showing that its precondition still holds at `mid`.

* `helper.success` recovers the source equation. Use it with an existing
  lemma about successful calls, such as `bump_effect` below.
* `helper.post contract input` recovers the postcondition of a proved
  `FunctionTotal` when `input` establishes its precondition at this call.
  The value and heap in that postcondition are the ones the caller saw.
* `helper.total` restricts the domain to exactly this entry and specifies
  the exact result. It does not justify another invocation on a larger
  domain. For a fresh entry use `contract.evidence args heap input`.

To build the initial total contract by a well-founded argument,
use [`FunctionTotal.verify_evidence`](##Examples.Language.CallDescent).
At each smaller index supply the decrease, arguments, heap and domain.
The hypothesis yields a value, a heap, the corresponding call evidence
and the smaller postcondition. This argument has no word width or time
parameter.

The two eliminators share the same path rules. An early return skips
both the call and its evidence. A helper gets no recursive hypothesis.

## When the proof already has its own descent

The counter below needs only the paths of its source action. A tree
proof may also carry a ghost shape, a height or the number of visits.
Instead of inserting those into the program, choose the existing
mathematical descent as the induction rule.

| Evidence already in hand | Interface | What the second proof receives |
| --- | --- | --- |
| A [derivation indexed by its inputs and outputs](##Examples.Language.SegmentBeats.Machine.Source) | `certified_fold% R returning C using [steps]` | Each direct child is replaced by its certificate. The observations for the children follow in constructor order. |
| A [unary induction rule](##Examples.Language.Splay.Correctness) on an abstract state | `certified_fold% via rule returning C by ...` | The original induction hypotheses, then child certificates and the parent certificate. |
| A [measured return](##Examples.Language.SuffixAutomaton.Execution) from a loop | `ArenaReturnsWith` | The result and final heap remain available alongside the cursor and instruction bound. |

For the indexed form, apply the family `R` to its fixed parameters,
leaving the indices open. Each step proves `C` at the parent using
ordinary constructor facts and `C` at the children. The recursive
derivation itself is unavailable inside the step. See the
[single-child example](##Examples.Language.CertifiedFold) for the
argument order. A later field whose type mentions the recursive proof
itself cannot generally survive this replacement.

The unary form accepts rules such as `branch_steps%`. In the proof
block, prove `C` once per named case, with `C` alone at smaller inputs.
Use the resulting declaration with ordinary `induction ... using`.
Choose the source contract as motive to recover totality, or supply
a different motive for measurement. Neither form proves a cost bound
until the observer justifies the price of each reached step.
-/

namespace ComplexityDocs.Verification.SourceInduction

open Complexity.Language

source_program Counter where
  def bump (xs : Buffer Nat) : Nat := do
    let x ← xs.get 0
    xs.set 0 (x + 1)
    return x + 1

  def collect (xs : Buffer Nat) (n : Nat) : Nat := do
    if n == 0 then
      return 0
    let total ← collect xs (n - 1)
    let next ← bump xs
    return total + next

variable {xs : Buffer .nat} {n start v : Nat} {h f : Heap}

/-!
## What changes in the heap?

First give the helper a reusable contract. Its single case supplies
the actual read and write. The last argument, here ignored with `_`,
is the successful equation for that case.
-/

private theorem bump_effect (success : Counter.bump xs h = Part.some (.ok v, f)) :
    h.read xs 0 = .ok start → v = start + 1 ∧ f.read xs 0 = .ok v := by
  induction success using Counter.bump.induct_eval with
  | case1 xs h x loaded f written _ =>
    intro before
    have same : x = start := Except.ok.inj (loaded.symm.trans before)
    exact ⟨by rw [same], Heap.read_write written⟩

/-!
Try `#check Counter.collect.induct_eval` to see the case arguments.
The zero case returns immediately. In the other case, `child` is the
recursive equation from `h` to `mid`, and `ih` proves the current motive
for it. The helper starts at `mid` and supplies only its equation.
Keep the initial read as a premise of the motive so that `ih before`
gives exactly the read needed by `bump_effect`.
-/

private theorem counter_after
    (success : Counter.collect xs n h = Part.some (.ok v, f)) :
    h.read xs 0 = .ok start → f.read xs 0 = .ok (start + n) := by
  induction success using Counter.collect.induct_eval with
  | case1 xs n h zero _ =>
    subst n
    exact fun before => before
  | case2 xs n h pos total mid child ih next f helper _ =>
    intro before
    obtain ⟨value, stored⟩ := bump_effect helper (ih before)
    rw [stored, value, Nat.add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-!
## What does the call return?

Now the recursive hypothesis is about the sum. To recover the read
at `mid`, apply the first theorem to `child`. Passing the original
read to the helper fails even though the buffer handle is the same.
-/

private def sumAfter (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumAfter start k + (start + (k + 1))

private theorem collected
    (success : Counter.collect xs n h = Part.some (.ok v, f)) :
    h.read xs 0 = .ok start → v = sumAfter start n := by
  induction success using Counter.collect.induct_eval with
  | case1 xs n h zero _ =>
    subst n
    exact fun _ => rfl
  | case2 xs n h pos total mid child ih next f helper _ =>
    intro before
    fail_if_success have stale := bump_effect helper before
    have current := counter_after child before
    have value := (bump_effect helper current).1
    cases n with
    | zero => contradiction
    | succ k => simp only [ih before, value, Nat.add_sub_cancel, sumAfter, Nat.add_assoc]

/-!
## What still needs a proof?

Even a buffer with no cells can take the early return. The equation
alone cannot supply the initial read.
-/

example (xs : Buffer .nat) (h : Heap) :
    Counter.collect xs 0 h = Part.some (.ok 0, h) := by
  rw [Counter.collect_eq]
  simp [source_eval]

/-!
To establish success for all legal inputs, justify each access and
prove descent separately. Here the count decreases on the nonzero path.

In [the interval maximum](##Examples.Language.PeakInduction),
`peak_terminates` establishes success on legal intervals.
`measured_of_success` uses the same induction principle as
`peak_of_success`. It applies the latter to the first child equation
to recover the array at the second child's entry. Each measured
hypothesis is paired with its own call equation. The author still
proves word ranges, work and depth bounds. `execute_by_induction`
requires a launch with sufficient memory and connects the result
and cost to one compiled run.

## Calls in a loop

A generated case for a loop contains its execution `run` and the
reachable calls `reached`. Import
`Complexity.Language.Verification.LoopInduction` for the next step.
Give `run.loop_invariant (I := invariant) reached init step` a proof
at the first head and a preservation proof for a true guard and
a normally completed body. The body starts in the state returned by
the guard, even when the guard writes to memory.

On normal exit the result contains the invariant at the last head
and the final false guard. On a return it contains the invariant,
the last true guard and the body returning the observed value.
In [the early exit example](##Examples.Language.ControlInduction)
the body cannot complete normally. In
[the bounded count](##Examples.Language.IterationInduction)
both exits can follow several completed iterations. The same
preservation argument applies to both. A separate proof that
the loop terminates needs a decreasing measure.
-/

end ComplexityDocs.Verification.SourceInduction
