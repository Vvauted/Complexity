/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.LinkedBudgets
import Examples.Language.ExchangeViewsCompiled

/-!
# Link a budget and publish an arena invocation

[Uniform budgets](ComplexityDocs/Verification/FunctionBudget.html) ·
[Measured exchange](ComplexityDocs/Verification/ExchangeViews.html)

Use this path for fixed storage when the structural range check covers
the function table. A successful source execution supplies the legal
accesses. The launch supplies the initial ranges and physical storage.
The compiler still checks the depth and time of the same execution.

The writer's budget lives in its own program. The generated embedding
identifies the actual target slot. The imported budget can be passed to
`function_budget%` just like a local one.
-/

namespace ComplexityDocs.Verification.LinkedBudgets

open Complexity.Language Ram.LanguageCompiler

section

open Complexity.Language.Examples.BorrowedWrite

example :
    (writerBudget.renameCalls Pair.imports.Implementation.embedding).steps =
      writerBudget.steps :=
  writerBudget.steps_renameCalls _

/- An unlinked budget from another program cannot justify this call. -/
#guard_msgs (drop info) in
#check_failure function_budget% Pair.program Pair.exchangeId using [writerBudget]

/-- Both calls use the same child depth. -/
example : exchangeBudget.nesting.val = 1 ∧ ¬ exchangeBudget.nesting.val ≤ 0 := by
  exact ⟨rfl, Nat.not_succ_le_zero _⟩

/-- The fixed route includes initialization. The arena price records
the core first. The independently inferred invocation bounds agree. -/
example : exchangeBudget.price.val = exchangeCost.val + 2 ∧
    exchangeBudget.steps = exchangeCost.invocation := ⟨rfl, rfl⟩

/-!
See [LinkedBudgets](##Examples.Language.LinkedBudgets) for the direct
call to `exchangeBudget.execute_arena launch (exchange_total a b) input`.
It retains the two array observations and the precise frame through
the source theorem. The arena cursor is unchanged. These conclusions
do not require the initial and final arrays to agree.

If the launch has spare stack capacity, give the comparison explicitly.
The launch must still provide physical storage for the specified depth.
-/

example {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    {xs ys : Buffer .nat} {i j : Nat} {a b : Array Nat} {heap : Heap}
    (input : observedPair a b xs ys i j heap) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Pair.program Pair.exchangeId 2 limit placement
      (Pair.exchange_args xs ys i j) heap cursor entry) :
    ∃ outcome : FunctionArenaExecution Pair.program Pair.exchangeId 2 limit placement
        (Pair.exchange_args xs ys i j) heap entry,
      exchanged a b xs ys i j heap outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ outcome.result.steps ≤ exchangeBudget.steps := by
  obtain ⟨outcome, effect, same, _, _, bound⟩ :=
    exchangeBudget.execute_arena launch (exchange_total a b) input
      (capacity := Nat.le_succ 1)
  exact ⟨outcome, effect, same, bound⟩

end

/-!
[ClipProgram](##Examples.Language.ClipProgram) calls an imported selection
operation twice. The operation itself can call a helper, so the maximum
internal nesting is two. All three functions must satisfy the range check,
including the Boolean literals in the caller. A certificate for the inner
helper alone cannot pay for the enclosing selector.
-/

open Complexity.Language.Examples.Choice

#guard_msgs (drop info) in
#check_failure function_budget% Bounds.program Bounds.clipId using
  [helperBudget.renameCalls Bounds.imports.Ops.embedding]

example : clipBudget.nesting.val = choiceBudget.nesting.val + 1 := rfl

example : clipProgram.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) :=
  clip_resources

end ComplexityDocs.Verification.LinkedBudgets
