/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BudgetExecution
import Complexity.Language.Eval.ViewAutomation
import Complexity.Language.Heap.Automation
import Complexity.Language.Heap.UpdatedView
import Complexity.Language.Syntax
import Complexity.Language.Verification.Entry

/-!
# Write through two views, then observe the first

Both writes are legal even if their absolute destinations coincide.
The second store needs its view at the intermediate heap. The final
read uses the two updated heaps in order.
-/

namespace Complexity.Language.Examples.WriteThrough

open Ram.LanguageCompiler
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def putRead (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (j : Nat)
      (first : Nat) (last : Nat) : Nat := do
    xs.set i first
    ys.set j last
    let observed ← xs.get i
    return observed

/-- An overlapping write wins exactly at the same absolute location. -/
def observed (xs ys : Buffer .nat) (i j first last : Nat) (h : Heap)
    (value : Nat) (finish : Heap) : Prop :=
  value = (if (ys.object, ys.offset + j) = (xs.object, xs.offset + i) then last else first) ∧
    Heap.PreservesOutside ({(xs.object, xs.offset + i)} ∪ {(ys.object, ys.offset + j)})
      h finish

/-- No separation premise or intermediate view is required from the author. -/
theorem putRead_total (a b : Array Nat) :
    Ops.putRead_contract
      (fun xs ys i j _ _ h => xs.Contents h a ∧ i < a.size ∧ ys.Contents h b ∧ j < b.size)
      observed := by
  apply (Ops.putRead_total_iff _ _).mpr
  rintro xs ys i j first last h ⟨left, hi, right, hj⟩
  apply eval_of_triple
  rw [Ops.putRead_eq]
  mvcgen_views
  constructor
  · simp only [Buffer.afterStore, Array.getElem_mapIdx, Array.getElem_set_self]
  · heap_frame

/-- Both stores and the read contribute to the caller's instruction bound. -/
def putReadBudget := function_budget% Ops.program Ops.putReadId

/-- The compiled invocation retains the source result and the two-cell frame. -/
theorem putRead_by_budget {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs ys : Buffer .nat) (i j first last : Nat) (a b : Array Nat) {h : Heap}
    (left : xs.Contents h a) (hi : i < a.size) (right : ys.Contents h b) (hj : j < b.size)
    {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Ops.program Ops.putReadId 0 limit placement
      (Ops.putRead_args xs ys i j first last) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Ops.program Ops.putReadId 0 limit placement
        (Ops.putRead_args xs ys i j first last) h entry,
      observed xs ys i j first last h outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ h.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ putReadBudget.price.val ∧ outcome.result.steps ≤ putReadBudget.steps :=
  putReadBudget.execute_arena_covered launch (putRead_total a b) ⟨left, hi, right, hj⟩

end Complexity.Language.Examples.WriteThrough
