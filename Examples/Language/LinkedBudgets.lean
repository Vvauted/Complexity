/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ExchangeViews
import Examples.Language.ClipProgram
import Complexity.Computability.Ram.Compiler.Language.Linking.Budget
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BudgetExecution
import Complexity.Computability.Ram.Compiler.Language.Program.Budget

/-!
# Two linked callers, two independent source contracts

Both programs only move or compare existing words. The first exchanges
cells through arbitrary borrowed views. The second calls an imported
selector which can itself call another helper. The structural checks
give a fixed price and nesting bound for both inputs to each branch.
-/

namespace Complexity.Language.Examples

open Ram.LanguageCompiler

namespace BorrowedWrite

/-- Infer the writer's cost and depth in its defining table. -/
def writerBudget := function_budget% Implementation.program Implementation.putId

/-- Both calls use the same linked certificate. -/
def exchangeBudget := function_budget% Pair.program Pair.exchangeId using
  [writerBudget.renameCalls Pair.imports.Implementation.embedding]

/-- All alias cases and final contents come from the source proof.
The launch supplies word and memory evidence for this fixed fragment. -/
theorem exchange_by_budget {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs ys : Buffer .nat) (i j : Nat) (a b : Array Nat) {heap : Heap}
    (input : observedPair a b xs ys i j heap) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Pair.program Pair.exchangeId 1 limit placement
      (Pair.exchange_args xs ys i j) heap cursor entry) :
    ∃ outcome : FunctionArenaExecution Pair.program Pair.exchangeId 1 limit placement
        (Pair.exchange_args xs ys i j) heap entry,
      exchanged a b xs ys i j heap outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ heap.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ exchangeBudget.price.val ∧ outcome.result.steps ≤ exchangeBudget.steps :=
  exchangeBudget.execute_arena launch (exchange_total a b) input

end BorrowedWrite

namespace Choice

/-- Each selector can use a nested helper. The two selections are sequential. -/
def clipBudget := function_budget% Bounds.program Bounds.clipId using
  [choiceBudget.renameCalls Bounds.imports.Ops.embedding]

example : clipBudget.nesting.val = 2 := rfl

/-- The registered scalar input and all three live frames have constant size. -/
theorem clip_resources :
    clipProgram.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) := by
  refine Complexity.Program.TimeSpaceOParsed.of_functionBudget clipProgram_correct clipBudget ?_
  exact ⟨0, 1, fun _ _ => Nat.le_refl 1⟩

end Choice

end Complexity.Language.Examples
