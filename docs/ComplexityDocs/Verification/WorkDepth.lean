/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.CostEquation
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Examples.Language.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.LocalBounds
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic

/-!
# Work and internal call depth for a decimal encoder

Below ten, return a single character code. Otherwise pack the tens and
units codes into one word. The two calls execute in sequence. Both add
work, but their frames are never needed simultaneously.

For inputs below 100, `packPair.cost` and `packPair.depth` recover the
separate bounds proved by `packCost` and `packDepth`. The caller's
wrapper adds two units of work and no internal frame.

For manual control, import `Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic`
and use `ram_source_bounds_step using [tensPair, unitsPair]` after the
split on the two-digit path. After any open premises, inspect work
first and depth second. Work adds both `callCost` terms. Depth takes
the maximum of the two calls' depths, each increased by one.

Import `Complexity.Computability.Ram.Compiler.Language.BoundArithmetic`
to try arithmetic on the goals from that step. Use `ram_source_bounds`
alone or supply the branch fact with `ram_source_bounds simp [digit]`.
On the long path, `ram_source_bounds using [tensPair, unitsPair] simp [digit, twoDigits]`
also unfolds the author's budget. The hints are simplification terms.
The step closes both comparisons here. Without the upper bound on the
input, the first call still requires `n < 100`.
To close one natural number inequality (`≤`), use `ram_bound` or `ram_bound [twoDigits]`.
If the comparison remains open, this tactic fails.

### When the body is already measured

A measured return at this statement and entry gives `measured.workDepth`.
Import `Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WorkDepth`.
Use `FunctionWorkDepth.of_stmt` to account for the two initialization
instructions. Its body premise must hold for every allowed input.

You can also use [`ram_from_measurement`](ComplexityDocs/Verification/FromMeasurement.html)
to apply this rule and find a common width for the finite inputs.
Use `ram_from_measurement using run.measured` when the run already
fixes the data. If the theorem takes a mathematical array absent
from the statement, supply it with
`ram_from_measurement using (measured (a := a))`. The current
contents and legal interval still have to be proved.

In the [range update](##Examples.Language.SegmentBeats.Machine.VisitBudget)
the measured execution already follows the actual pushes and the two
child visits. The same evidence provides the caller's bounds without
another induction. The [bisection example](##Examples.Language.PeakBudget)
also uses this route. For a different realization of the same entry,
the compiler gives the same count, and source determinism identifies
the calls reached before each return. The new realization keeps its
own word and heap evidence.

One sufficient width for the measurement therefore suffices for this
conditional result. An actual launch at a given width still needs
its own evidence. For example, a cell containing `2 ^ w` cannot be
encoded at width `w`.

### Reuse the price of an inferred helper

A paired certificate can expose a helper price as `budget.price.val`
while a recurrence names the body cost plus initialization. If both
charges occur for the same helper in the comparison, `ram_bound` can
match the complete operands by definitional equality. It can also
recognize a helper with zero internal nesting and expose the work
and depth of a locally constructed `FunctionBudgetOn`.

Supply the definitions of the recurrence as simplification hints.
For a different price requiring a mathematical identity, use
`budget.named` with your proof. For a larger allowance, prove the
inequality separately. The recurrence and the progress argument
remain the author's responsibility.

### Choose a contract at each call

Import `Complexity.Computability.Ram.Compiler.Language.LocalBounds` and use
`ram_source_bounds +local using [unitsPair, tensPair] simp [digit, twoDigits]`
on both branches. The list can be in either order. The short path has no
calls. On the long path the step looks up each function in its program.
For `unitsCode` it also sees the local proof `single` for inputs below ten.
Only `unitsPair` applies because the branch gives `¬ n < 10`.

The step collects local `FunctionWorkDepth` proofs with determined types.
When a recursive hypothesis is the only certificate needed, omit `using`.
With competing certificates it tries `ram_call_input` on the actual arguments
and heap. If several apply, choose one with the explicit form without
`+local`. With a single certificate an unproved input remains a goal.

### Branches determined by reads

A successful read at the current heap can justify a cheaper branch.
Both passes recognize definitionally equal presentations of the same
heap, cell type, buffer and index. For example, the read at `i`
may be used for the last cell of a prefix of length `i.succ`. Both
passes first look for a matching local read equation. Otherwise,
`seen : xs.Contents heap values` and `hi : i < values.size` suffice
to identify the loaded value. Supply the index bound explicitly if
it needs arithmetic. Prefer a read equation when the proof already
names the loaded value.
Knowing `limit < amount` also rules out the opposite test `amount < limit`.
The guard prover turns a Boolean decision into a proposition before using
arithmetic. When only propositional equality of the read locations is known,
transport the equation first. After a write or a call at a different heap,
prove the observation again or use a frame. Without enough evidence
both branches can still require bounds. See [a skipped call](##Examples.Language.ReadGuards)
and [recursion on a buffer](##Examples.Language.WorkDepth). To discharge
a recursive input from the same facts, use
[`ram_call_input`](ComplexityDocs/Verification/CallInputs.html).

These bounds concern successful realized executions. They do not establish
termination, a sufficient word width or a bound on heap storage.
-/

namespace ComplexityDocs.WorkDepth

open Complexity.Language Ram.LanguageCompiler

source_program Decimal where
  def tensCode (n : Nat) : Nat := do
    if n < 100 then
      return n / 10 + 48
    else
      return (n / 10) % 10 + 48

  def unitsCode (n : Nat) : Nat := do
    if n < 10 then
      return n + 48
    else
      return n % 10 + 48

  def pack (n : Nat) : Nat := do
    if n < 10 then
      return n + 48
    else
      let high ← tensCode n
      let low ← unitsCode n
      return high * 256 + low

open Decimal

private theorem tensCost : FunctionCostBound program tensCodeId
    (fun a _ => (a.get .here : Nat) < 100) (fun _ _ => 21) := by
  ram_source_cost (n)

private theorem tensDepth : FunctionDepthBound program tensCodeId
    (fun a _ => (a.get .here : Nat) < 100) (fun _ _ => 0) := by
  ram_source_depth_intro (n)
  intro heap small
  ram_source_depth_step

private theorem unitsCost : FunctionCostBound program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 20) := by
  ram_source_cost (n)

private theorem unitsDepth : FunctionDepthBound program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 0) := by
  ram_source_depth_intro (n)
  intro heap large
  have digit : ¬ n < 10 := Nat.not_lt.mpr large
  ram_source_depth_step

/-- Two calls followed by multiplication, addition and return. The outer
comparison costs four and taking the false branch costs two. -/
private def twoDigits : Nat :=
  4 + (callCost program tensCodeId 21 + (callCost program unitsCodeId 20 + 12)) + 2

private theorem packCost : FunctionCostBound program packId
    (fun a _ => (a.get .here : Nat) < 100)
    (fun a _ => (if (a.get .here : Nat) < 10 then 15 else twoDigits) + 2) := by
  ram_source_cost_intro (n)
  intro heap small
  by_cases digit : n < 10 <;> apply StmtCostBound.mono
  · ram_source_cost_step
  · simp [digit, primCodeSize]
  · ram_source_cost_step using [tensCost, unitsCost]
    all_goals omega
  · simp [digit, twoDigits, primCodeSize, fieldCount, Nat.add_assoc]

private theorem packDepth : FunctionDepthBound program packId
    (fun a _ => (a.get .here : Nat) < 100)
    (fun a _ => if (a.get .here : Nat) < 10 then 0 else 1) := by
  ram_source_depth_intro (n)
  intro heap small
  by_cases digit : n < 10 <;> apply StmtDepthBound.mono
  · ram_source_depth_step
  · simp [digit]
  · ram_source_depth_step using [tensDepth, unitsDepth]
    all_goals omega
  · simp [digit]

/-- Give both projections the same function and domain. -/
private theorem tensPair : FunctionWorkDepth program tensCodeId
    (fun a _ => (a.get .here : Nat) < 100) (fun _ _ => 21) (fun _ _ => 0) :=
  ⟨tensCost, tensDepth⟩

private theorem unitsPair : FunctionWorkDepth program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 20) (fun _ _ => 0) :=
  ⟨unitsCost, unitsDepth⟩

/-- Split once on the number of digits. The final two comparisons in
each branch check work first, then simultaneous internal call depth. -/
private theorem packPair : FunctionWorkDepth program packId
    (fun a _ => (a.get .here : Nat) < 100)
    (fun a _ => (if (a.get .here : Nat) < 10 then 15 else twoDigits) + 2)
    (fun a _ => if (a.get .here : Nat) < 10 then 0 else 1) := by
  ram_source_bounds_intro (n)
  intro heap small
  have single : FunctionWorkDepth program unitsCodeId
      (fun a _ => (a.get .here : Nat) < 10) (fun _ _ => 17) (fun _ _ => 0) := by
    ram_source_bounds_intro (m)
    intro h digit
    ram_source_bounds simp [digit]
  by_cases digit : n < 10 <;>
    ram_source_bounds +local using [unitsPair, tensPair] simp [digit, twoDigits]

-- Keep the slot and numbers fixed. A depth proof on one-digit inputs
-- cannot be paired directly with work on inputs of at least ten.
private theorem checkDomain : FunctionWorkDepth program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 20) (fun _ _ => 0) := by
  have other : FunctionDepthBound program unitsCodeId
      (fun a _ => (a.get .here : Nat) < 10) (fun _ _ => 0) := by
    ram_source_depth_intro (n)
    intro heap digit
    ram_source_depth_step
  fail_if_success exact ⟨unitsCost, other⟩
  fail_if_success exact ⟨unitsCost, tensDepth⟩
  fail_if_success exact ⟨unitsCost, by assumption⟩
  exact ⟨unitsCost, unitsDepth⟩

-- Compare with the same inferred charges on the two-call path. Each
-- shortfall is checked independently before supplying the full bound.
private theorem checkLimits : FunctionWorkDepth program packId
    (fun a _ => 10 ≤ (a.get .here : Nat) ∧ (a.get .here : Nat) < 100)
    (fun _ _ => twoDigits + 2) (fun _ _ => 1) := by
  ram_source_bounds_intro (n)
  intro heap range
  have large : 10 ≤ n := range.1
  have digit : ¬ n < 10 := Nat.not_lt.mpr large
  fail_if_success ram_source_bounds using [tensPair, unitsCost] simp [twoDigits]
  fail_if_success
    clear range
    ram_source_bounds using [tensPair, unitsPair] simp [twoDigits]
    done
  fail_if_success
    clear range
    ram_source_bounds +local using [unitsPair, tensPair] simp [twoDigits]
    all_goals done
  -- Both units contracts apply on this path. Select one explicitly below.
  have double : FunctionWorkDepth program unitsCodeId
      (fun a _ => 10 ≤ (a.get .here : Nat) ∧ (a.get .here : Nat) < 100)
      (fun _ _ => 20) (fun _ _ => 0) := by
    ram_source_bounds_intro (m)
    rintro h ⟨lo, _⟩
    have notDigit : ¬ m < 10 := Nat.not_lt.mpr lo
    ram_source_bounds simp [notDigit]
  fail_if_success ram_source_bounds +local using [unitsPair, tensPair] simp [twoDigits]
  -- Keep the two outer comparisons pending while checking the body.
  apply StmtWorkDepth.mono (work := twoDigits) (bound := 1)
  ram_source_bounds using [tensPair, unitsPair] simp [twoDigits]
  · show n < 100
    exact range.2
  · guard_target =ₛ twoDigits ≤ twoDigits
    fail_if_success
      refine Nat.le_trans ?_ (Nat.sub_le twoDigits 1)
      ram_bound [twoDigits]
    ram_bound [twoDigits]
  · guard_target =ₛ (1 : Nat) ≤ 1
    fail_if_success
      refine Nat.le_trans ?_ (Nat.zero_le 1)
      ram_bound
    ram_bound

/-!
## Charge two smaller calls

Suppose two subproblems have ranks `m` and `n`. Their parent has room for
both ranks and at least one more unit. The algorithm proof supplies this
progress inequality. The price of one unit must cover both fixed call
charges and the remaining local instructions.

Use `ram_bound` on the final comparison, or let `ram_source_bounds` try it
after a structural step. Supply progress as a natural inequality (`≤` or
`<`) whose nonconstant summands occur as ranks in the products. The tactic
scales that fact by the common price and distributes multiplication over
addition. The program and call targets below stay symbolic.
-/

section

variable {m n parent unit extra : Nat}

/-- A unit of rank pays for both call overheads and the remaining local work. -/
private theorem twoCalls {s : List Signature} (p : Complexity.Language.Program s)
    (first second : Fin s.length) (progress : m + n + 1 ≤ parent)
    (fits : callCost p first 0 + callCost p second 0 + extra ≤ unit) :
    callCost p first (unit * m) + (callCost p second (unit * n) + extra) ≤
      unit * parent := by
  fail_if_success
    clear progress
    ram_bound
  guard_target =ₛ callCost p first (unit * m) + (callCost p second (unit * n) + extra) ≤
    unit * parent
  ram_bound

/-- The price may also appear on the right of both ranks. -/
private theorem rankFirst (progress : m + n + 1 ≤ parent) (fits : extra ≤ unit) :
    m * unit + n * unit + extra ≤ parent * unit := by
  fail_if_success
    have short : extra ≤ unit + 1 := fits.trans (Nat.le_succ _)
    clear fits
    ram_bound
  guard_target =ₛ m * unit + n * unit + extra ≤ parent * unit
  -- Leave the intermediate bound open, then choose it explicitly.
  apply Nat.le_trans
  · fail_if_success ram_bound
    exact Nat.le_refl _
  · ram_bound

/-- Two contracts can write the price on different sides. Here the parent
reserves one additional unit explicitly. -/
private theorem mixedPrices (progress : m + n ≤ parent) (fits : extra ≤ unit) :
    m * unit + unit * n + extra ≤ (parent + 1) * unit := by
  ram_bound

end

/-!
Without progress the child charges need not fit. Allowing the remaining
work to exceed one unit by even one instruction also leaves a gap when
the ranks use all available room. The tactic leaves an unknown bound
for the author to choose. Supply separate proofs for nonlinear estimates
or different unit prices. These work comparisons imply no depth bound,
source termination or word safety.
-/

/-!
## Name the encoder's peak depth

The uniform encoder budget covers both branches on all inputs.
Its sequential calls share a frame level. Import
`Complexity.Computability.Ram.Compiler.Language.FunctionBudget`.
`FunctionBudget.named`
checks the proposed names against the inferred work and depth by
`rfl` unless supplied with explicit equalities. The work already
includes initialization.
-/

private def tens := function_budget% program tensCodeId
private def units := function_budget% program unitsCodeId
private def encoder := function_budget% program packId using [tens, units]
private def sharedDepth := max tens.nesting.val units.nesting.val + 1

private theorem uniform : FunctionWorkDepth program packId (fun _ _ => True)
    (fun _ _ => encoder.price.val) (fun _ _ => sharedDepth) :=
  encoder.named encoder.price.val sharedDepth

#guard_msgs (drop info) in
#check_failure encoder.named encoder.price.val 0
#guard_msgs (drop info) in
#check_failure encoder.named (encoder.price.val - 2) sharedDepth
#guard_msgs (drop info) in
#check_failure function_budget% program packId using [tens]

/-!
## Price a recursive scan

The [suffix counter](##Examples.Language.WorkDepth) reads the last cell of
a prefix and recurses only on a match. Reserve one layer per match and
one for stopping. Each layer includes the emitted body size and the
fixed overhead of calling the counter. This is a conservative allowance.

Import `Complexity.Computability.Ram.Compiler.Language.CostEquation`.
`ram_cost_eq expanded := layer [emitted]` exposes the body size on the
right of an equation while keeping `layer` intact in products. Omit the
brackets when the cost definition already contains `sourceCodeSize`.
The equation helps with arithmetic. The structural proof below checks
the actual calls, initialization and depth.
-/

section
open _root_.WorkDepth

private def emitted := sourceCodeSize
  (Ram.LocalCompiler.calleeLocals (lowerProgram Trailing.program)) Trailing.countBody

private def layer := callCost Trailing.program Trailing.countId 0 + emitted

-- The emitted body alone cannot even cover a call with just initialization.
private theorem insufficient : emitted < callCost Trailing.program Trailing.countId 2 := by
  decide

private theorem charge (child parent : Nat) (progress : child < parent) :
    callCost Trailing.program Trailing.countId (child * layer + 2) ≤ parent * layer := by
  ram_cost_eq fixed := emitted
  fail_if_success
    have short : callCost Trailing.program Trailing.countId (child * emitted + 2) ≤
        (child + 1) * emitted := by ram_bound
  ram_cost_eq expanded := layer [emitted]
  fail_if_success
    clear progress
    ram_bound
  ram_bound

private theorem scan (values : Array Nat) (key len : Nat) :
    FunctionWorkDepth Trailing.program Trailing.countId (input values key len)
      (fun _ _ => (run values key len + 1) * layer + 2) (fun _ _ => run values key len) := by
  ram_cost_eq expanded := layer [emitted]
  induction len using run.induct_unfolding values key <;>
    ram_source_bounds_intro (xs target n) <;>
    rintro heap ⟨rfl, rfl, seen, fits⟩
  case case1 => ram_source_bounds +local
  case' case2 i guard ih | case3 i guard =>
    have hi : i < values.size := fits
    simp only [Array.getElem?_eq_getElem hi, Option.some.injEq] at guard
    ram_source_bounds +local

/-!
### Put initialization in the fixed charge

For the same counter, reserve 29 instructions for stopping and two for
initialization. Each matching cell adds the call overhead and 36 more
instructions, as in `WorkDepth.core`. The work formula can end in a
product. `ram_source_bounds_intro` leaves initialization for the work
comparison in this case. The recursive hypothesis already includes
initialization of the child. Only the matching branch needs it.
-/

private theorem scanByMatches (values : Array Nat) (key len : Nat) :
    FunctionWorkDepth Trailing.program Trailing.countId (input values key len)
      (fun _ _ => 31 + run values key len * (callCost Trailing.program Trailing.countId 0 + 36))
      (fun _ _ => run values key len) := by
  induction len using run.induct_unfolding values key <;>
    ram_source_bounds_intro (xs target n) <;>
    rintro heap ⟨rfl, rfl, seen, fits⟩
  case case1 => ram_source_bounds
  case case2 i guard ih | case3 i guard =>
    have hi : i < values.size := fits
    simp only [Array.getElem?_eq_getElem hi, Option.some.injEq] at guard
    ram_source_bounds +local

end

end ComplexityDocs.WorkDepth
