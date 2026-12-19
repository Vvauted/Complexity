/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.BudgetResources

/-!
# Reuse a checked budget at a fixed word width

[Measure a call](ComplexityDocs/Verification/BudgetMeasurement.html) ·
[Reserve input objects](ComplexityDocs/Verification/ReservedBases.html)

For a range-preserving implementation with bounded call structure,
`Correct.budget_footprint` takes a separate `FunctionBudget` and
checks the actual source table. A successful evaluation supplies
the executed path. The budget bounds its instructions and nesting.
The two array example `Offer.relay_resources` also needs to count
both preloaded arrays.

The selector below uses the same proof for all inputs, followed by
a separate deployment claim about byte-sized fields at width 64.
The literal instruction budget is the original full invocation
price. The physical bound counts the initial reservation and both
live frames. The entry and helper are charged once each.
-/

namespace ComplexityDocs.Verification.ProgramBudget

open Complexity.Program Complexity.Language.Examples.Choice Ram.LanguageCompiler

example : choiceProgram.TimeSpaceBoundParsed some (fun x => x.2.1 ≤ 255 ∧ x.2.2 ≤ 255)
    64 (fun _ => choiceBudget.steps) (fun _ => 1 + choiceProgram.frameBudget 1) := by
  apply TimeSpaceBoundParsed.of_footprint (choiceProgram_correct.budget_footprint choiceBudget)
  · refine ⟨by decide, ?_, by decide⟩
    rw [lowerCode, Ram.LocalCompiler.rawLink_length]
    decide +kernel
  rintro ⟨high, x, y⟩ _ ⟨⟩ ⟨hx, hy⟩
  refine ⟨trivial, ?_, (choiceProgram.invocationBound_budget choiceBudget (by decide)).le, le_rfl⟩
  apply width_le_of_word_bounds (lengthBound := 3) (valueBound := 255)
  · exact Nat.le_refl _
  · intro n hn
    change n ∈ [if high then 1 else 0, x, y] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · split <;> decide
    · exact hx
    · exact hy
  · decide

/-- Adding initialization to a price that already includes it
would overstate this certificate by two instructions. -/
example {α β : Type} [Input α] [Output β] (p : Complexity.Program α β)
    (budget : FunctionBudget p.source p.fn) :
    p.invocationBound budget.price.val = budget.steps + 2 := by
  simp only [invocationBound, FunctionBudget.steps, Ram.LocalCompiler.Function.callSteps_eq]
  omega

end ComplexityDocs.Verification.ProgramBudget
