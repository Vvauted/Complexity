/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BudgetExecution
import Complexity.Language.Syntax
import Complexity.Language.Eval.ViewAutomation
import Complexity.Language.Verification.Entry
import Complexity.Language.Heap.UpdatedView

/-!
# Copying a bit and rereading its source

The source and destination may coincide. The last read uses the array at
the heap reached by the write, including when both indices are equal.
-/

namespace Complexity.Language.Examples.BitOverwrite

open Ram.LanguageCompiler
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def overwrite (xs : Buffer Bool) (i : Nat) (j : Nat) : Bool := do
    let bit ← xs.get i
    xs.set j bit
    let current ← xs.get i
    return current

/-- The source bit survives. The destination is the only possible change,
and every overlapping Boolean view observes the same physical store. -/
def copied (a : Array Bool) (xs : Buffer .bool) (i j : Nat)
    (h : Heap) (out : Bool) (finish : Heap) : Prop :=
  ∃ (hi : i < a.size) (hj : j < a.size), out = a[i] ∧
    xs.CellUpdate h finish a j hj a[i] ∧
    ∀ (ys : Buffer .bool) (b : Array Bool), ys.Contents h b →
      ys.Contents finish (xs.afterStore j a[i] ys b)

/-- Both indices must be valid, with no distinctness requirement. -/
theorem overwrite_total (a : Array Bool) :
    Ops.overwrite_contract (fun xs i j h => xs.Contents h a ∧ i < a.size ∧ j < a.size)
      (copied a) := by
  apply (Ops.overwrite_total_iff _ _).mpr
  rintro xs i j h ⟨seen, hi, hj⟩
  apply eval_of_triple
  rw [Ops.overwrite_eq]
  mvcgen_views
  rename_i update
  refine ⟨hi, hj, ?_, update, fun _ _ obs => update.contents_after obs⟩
  by_cases sameIndex : j = i
  · subst j
    simp only [Array.getElem_set_self]
  · exact Array.getElem_set_ne hj hi sameIndex

/-- Inferred cost of both reads, the intervening write and the return. -/
def overwriteBudget := function_budget% Ops.program Ops.overwriteId

/-- The same invocation realizes the source contract and both step bounds. -/
theorem overwrite_by_budget {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs : Buffer .bool) (i j : Nat) (a : Array Bool) {h : Heap}
    (seen : xs.Contents h a) (hi : i < a.size) (hj : j < a.size) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Ops.program Ops.overwriteId 0 limit placement
      (Ops.overwrite_args xs i j) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Ops.program Ops.overwriteId 0 limit placement
        (Ops.overwrite_args xs i j) h entry,
      copied a xs i j h outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ h.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ overwriteBudget.price.val ∧ outcome.result.steps ≤ overwriteBudget.steps :=
  overwriteBudget.execute_arena_covered launch (overwrite_total a) ⟨seen, hi, hj⟩

end Complexity.Language.Examples.BitOverwrite
