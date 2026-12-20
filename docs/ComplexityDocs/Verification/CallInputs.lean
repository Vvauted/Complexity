/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.CallBudget
import Complexity.Computability.Ram.Compiler.Language.Linking.Budget
import Examples.Language.ClipProgram

/-!
# Checking a callee's input

A caller advances the shorter of two prefixes by one. The helper computes
the remaining gap. Its domain excludes truncated subtraction and requires
both prefixes to fit in the original input. Use `ram_call_input` on one
instantiated precondition. Here it projects the generated arguments and
uses the caller's strict inequality. The sibling goal stays open.

## Chain two calls

Use `ram_source_calls using [(first, firstSpec), (second, secondSpec)]`
in execution order. Supply realizability, a work bound or a paired
`FunctionWorkDepth` proof according to the goal. Each specification proves
a source postcondition. The second input uses the value and heap returned
by the first call, even when the two calls name the same function.

* In [two traversals](##Examples.Language.TraversalCompositionCompiled),
  separation and the first call's frame preserve the other view.
* In [two recursive scans](##Examples.Language.DependentCalls), the first
  result is the second prefix length. Heap preservation alone would leave
  the length equality unproved. Add `via embedding` after the closing
  bracket to import all the contracts from one function table.

On a paired statement, calls can be separated by a determined read,
assignment, store or branch. The same helper contract used in a
source proof can supply the current contents and frame after a
write. See the [store and fetch](ComplexityDocs/Verification/CurrentCalls.html)
proof starting with just the initial array and index bound. The
structural pass prices the remaining continuation. Sequential calls
add work and reuse stack capacity. A uniform continuation price can
depend on the original
mathematical inputs. Use an explicit combination rule when the price
must instead vary with a fresh result. Unproved inputs remain goals at
their call sites. Arithmetic may still require `ram_bound [definition]`.

## Let the reached input choose the contracts

Import `Complexity.Program.Automation` or the focused module
`Complexity.Computability.Ram.Compiler.Language.LocalCalls`.
For a paired statement, try `ram_source_calls +local using [spec, bound]`.
List source and resource proofs in any order. The tactic also
considers fully specified local contracts. Write `function_budget% p f on pre +local using [...]` to
infer both allowances on a given domain.

* In the [maximum of a range](##Examples.Language.PeakBudget),
  `ram_source_calls +local using [peak_total a]` reuses one specification
  for both halves. The two child certificates have the same function
  index. Each applies only to its own range.
* In [three alternating traversals](##Examples.Language.AlternatingBudget),
  the last call returns to the first view after a write. A previously
  valid specification can now have an unsatisfied precondition.
  Append `via embedding` to transport the explicit list. Local proofs
  are already in the caller's table.

## One theorem for several snapshots

When a contract begins with data parameters, list the theorem once.
For example, `source_path +local calls [lower_at]` can specialize
the helper to the old value of a cell and then to its new value.
An exact argument environment, a local predicate or an observed read
can identify a parameter. The final check uses the actual heap even
when an earlier observation suggested a possible array. A caller still
needs evidence for any intervening frame.

Supply the program, callee and any proof arguments in advance. Give a
specific instance if the input leaves data undetermined or several
specializations apply. The tactic does not search all local functions.

## One equation for a specific invocation

If you already have `run : P.eval f args h = Part.some (.ok v, h')`,
list `run` as a source proof. An equation for the generated function
works too. It identifies both the arguments and heap at entry, then
the value and heap on return. A different entry needs a separate
proof. The source tactic `source_path +local calls [run]` uses the
same rule without resource hypotheses. Explicit equations are converted
before applying `via`. Ordinary equations in the local context are
ignored unless listed. Use `FunctionTotal.of_eval_at run` in an
ordered contract slot.

Selection checks the function in the actual program and the input at
the reached heap. A proof can be used repeatedly. Repeating the same
contract type does not require a choice. If two different source
contracts apply, even at equal cost, give ordered pairs explicitly.
Use the same ordered form to inspect a missing input or supply an
additional mathematical fact. A hoped-for price never selects a proof.
-/

namespace ComplexityDocs.Verification.CallInputs

open Complexity.Language Ram.LanguageCompiler

source_program Prefix where
  def gap (short : Nat) (long : Nat) : Nat := do
    return long - short

private def ordered (size short long : Nat) : Prop :=
  short ≤ long ∧ long ≤ size

variable {i j n : Nat}

example (bounds : i + 1 < j ∧ j ≤ n) :
    Prefix.gap_onArgs (ordered n) (Prefix.gap_args (i + 1) j) ∧ i < n := by
  constructor
  fail_if_success
    have : Prefix.gap_onArgs (ordered n) (Prefix.gap_args j (i + 1)) := by
      ram_call_input
  ram_call_input
  exact lt_of_lt_of_le (by omega : i < j) bounds.2

/-!
If the size bound is missing, the whole input remains. Supply the missing
fact before retrying, or prove the original predicate directly.
-/

example (step : i < j) (limit : j ≤ n) :
    Prefix.gap_onArgs (ordered n) (Prefix.gap_args (i + 1) j) := by
  fail_if_success
    clear limit
    ram_call_input
  exact ⟨Nat.succ_le_of_lt step, limit⟩

/-!
## Check observations at the call site

Two reads at definitionally equal indices give the same value on the same
heap. To carry contents through a store, supply separation as well.
-/

variable {before after : Heap} {src dst : Buffer .nat} {xs : Array Nat} {x y : Nat}

example (loaded : after.read src i = .ok x)
    (known : after.read src (i + 0) = .ok y) : x = y := by
  ram_call_input

example (loaded : after.read src i = .ok x) (old : before.read src i = .ok y)
    (same : before = after) : x = y := by
  fail_if_success
    clear same
    ram_call_input
  subst before
  ram_call_input

example (seen : src.Contents before xs) (write : before.write dst i x = .ok after)
    (apart : src.Disjoint dst) : src.Contents after xs := by
  fail_if_success
    clear apart
    ram_call_input
  ram_call_input

/-!
## Infer a budget on a domain

Import `Complexity.Computability.Ram.Compiler.Language.CallBudget` for
`function_budget% program fn on pre using [(jointBounds, sourceTotal), ...]`.
The calls may have local work between them. See [a cell update](ComplexityDocs/Verification/IntermediateCalls.html) for an assignment and a store.
A test requires a proved direction. A read or write requires evidence on
the reached heap. An unsupported prefix must be proved separately.
Give one pair per call in execution order. Append `via embedding` only
when the pairs come from a common imported table.

[Clipping](##Examples.Language.ClipProgram) calls the same selector twice.
For an ordered interval, raising the input to its lower endpoint `lo`
and then capping it at the upper endpoint preserves the lower bound.
Use `choiceBudget.property` for both calls. It pairs the selector's
body price, including initialization, with its internal call depth.
The selector may call a helper. Its source contract still needs to
describe the result required at each call site.
-/

open Complexity.Language.Examples.Choice

private theorem raiseLower : Ops.choose_contract (fun high _ _ _ => high = true)
    (fun _ x _ _ v _ => x ≤ v) := by
  apply Ops.choose_total.consequence (fun _ _ _ => trivial)
  intro args heap v finish high result
  rw [result.1, choose_eq, if_pos high]
  exact le_max_left _ _

private theorem cap (lo : Nat) : Ops.choose_contract
    (fun high x y _ => high = false ∧ lo ≤ x ∧ lo ≤ y)
    (fun _ _ _ _ v _ => lo ≤ v) := by
  apply Ops.choose_total.consequence (fun _ _ _ => trivial)
  rintro args heap v finish ⟨high, hx, hy⟩ result
  rw [result.1, choose_eq, if_neg (by simp [high])]
  exact le_min hx hy

/-!
The first call establishes `lo ≤ raised`. The caller supplies `lo ≤ high`.
These are the two inequalities needed by `cap lo` at the second call.

The term returns a `FunctionBudgetOn program fn pre`. Its `.work` includes
body initialization and its `.depth` excludes the outer frame. Both numbers
may depend on fixed parameters such as `lo`. They must be chosen before
opening the arguments and heap, independently of fresh results and width.
`.property` proves both bounds for realized returns on this domain.
The caller still needs separate proofs of totality and realizability.
-/

private def clip (lo : Nat) :=
  function_budget% Bounds.program Bounds.clipId on
    (Bounds.clip_onArgs (fun low _ high _ => low = lo ∧ lo ≤ high))
    using [(choiceBudget.property, raiseLower), (choiceBudget.property, cap lo)]
    via Bounds.imports.Ops.embedding

example (lo : Nat) : FunctionWorkDepth Bounds.program Bounds.clipId
    (Bounds.clip_onArgs (fun low _ high _ => low = lo ∧ lo ≤ high))
    (fun _ _ => (clip lo).work) (fun _ _ => (clip lo).depth) :=
  (clip lo).property

/-!
The original form returns a `FunctionBudget` over all inputs. Here the
body costs agree. The two selectors reuse the same two internal levels.
-/

private def uniform := function_budget% Bounds.program Bounds.clipId using
  [choiceBudget.renameCalls Bounds.imports.Ops.embedding]

example (lo : Nat) : (clip lo).work = uniform.price.val := rfl
example (lo : Nat) : (clip lo).depth = 2 := rfl

/-!
The inner helper's budget cannot pay for the selector. The selector's
paired proof also cannot be reused with its initialization removed.
-/

variable (lo : Nat)

#guard_msgs (drop info) in
#check_failure function_budget% Bounds.program Bounds.clipId on
  (Bounds.clip_onArgs (fun low _ high _ => low = lo ∧ lo ≤ high))
  using [(helperBudget.property, raiseLower), (choiceBudget.property, cap lo)]
  via Bounds.imports.Ops.embedding

#guard_msgs (drop info) in
#check_failure (show FunctionWorkDepth Ops.program Ops.chooseId (fun _ _ => True)
  (fun _ _ => choiceBudget.price.val - 2) (fun _ _ => choiceBudget.nesting.val)
  from choiceBudget.property)

/-!
Removing the endpoint order leaves the second input unproved. The
selector itself still terminates on reversed intervals. Supplying only
its model equation for the first call also leaves the lower bound to
prove. Use `ram_source_calls` interactively to inspect open premises.
-/

#guard_msgs (drop info) in
#check_failure function_budget% Bounds.program Bounds.clipId on
  (Bounds.clip_onArgs (fun low _ _ _ => low = lo))
  using [(choiceBudget.property, raiseLower), (choiceBudget.property, cap lo)]
  via Bounds.imports.Ops.embedding

#guard_msgs (drop info) in
#check_failure function_budget% Bounds.program Bounds.clipId on
  (Bounds.clip_onArgs (fun low _ high _ => low = lo ∧ lo ≤ high))
  using [(choiceBudget.property, Ops.choose_total), (choiceBudget.property, cap lo)]
  via Bounds.imports.Ops.embedding

end ComplexityDocs.Verification.CallInputs
