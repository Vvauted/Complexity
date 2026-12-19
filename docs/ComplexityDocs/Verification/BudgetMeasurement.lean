/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionBudget
import Complexity.Language.Syntax

/-!
# Measuring a nested update from its source execution

[Function budgets](ComplexityDocs/Verification/FunctionBudget.html) ·
[Measured returns](ComplexityDocs/Verification/ArenaReturns.html)

The innermost call replaces a cell. Its caller copies a value from another
index and returns the displaced word. Both indices may refer to the same
cell. Each budget uses only the direct callee's certificates.
-/

namespace ComplexityDocs.Verification.BudgetMeasurement

open Complexity.Language Ram.LanguageCompiler

source_program CopyCell where
  def replace (xs : Buffer Nat) (i : Nat) (v : Nat) : Nat := do
    let old ← xs.get i
    xs.set i v
    return old

  def copy (xs : Buffer Nat) (i : Nat) (j : Nat) : Nat := do
    let v ← xs.get i
    let old ← replace xs j v
    return old

  def duplicate (xs : Buffer Nat) (j : Nat) : Nat := do
    let old ← copy xs 0 j
    return old

private def replaceBudget := function_budget% CopyCell.program CopyCell.replaceId
private def copyBudget := function_budget% CopyCell.program CopyCell.copyId using [replaceBudget]
private def budget := function_budget% CopyCell.program CopyCell.duplicateId using [copyBudget]

example : budget.nesting.val = 2 := rfl

/-!
Take the successful execution from the source proof. It already witnesses
the validity of the accesses. The width, initial ranges and structural
range check justify realization. An unchanged cursor allows the contents
of the existing object to change.
-/

example {w limit cursor : Nat} {xs : Buffer .nat} {j old : Nat} {h : Heap}
    (positive : 0 < w) (locals : EnvFits w (CopyCell.duplicate_args xs j))
    (cells : HeapFits w h) {finish : State _}
    (execution : Exec CopyCell.program (CopyCell.program.body CopyCell.duplicateId)
      ⟨CopyCell.duplicate_args xs j, h⟩ finish (.returned old)) :
    ArenaReturns CopyCell.program w limit 2 (CopyCell.program.body CopyCell.duplicateId)
      ⟨CopyCell.duplicate_args xs j, h⟩ cursor cursor (budget.price.val - 2) := by
  have bodies : ∀ f, RangePreserving w (CopyCell.program.body f) := by ram_source_ranges
  fail_if_success
    clear positive
    exact budget.measured_of_exec (by assumption) bodies locals cells execution limit cursor
  exact budget.measured_of_exec positive bodies locals cells execution limit cursor

/-!
For input-dependent bounds, use `FunctionCostBound.arena_of_exec` with
the depth certificate and both preconditions. It gives readiness for the
supplied execution and a charge `steps + 2 ≤ price args h`. The two steps
initialize the function. Pass only the core bound to `ArenaReturns`.
A machine launch still requires input placement and frame capacity.
-/

end ComplexityDocs.Verification.BudgetMeasurement
