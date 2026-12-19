/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BudgetExecution
import Complexity.Language.Syntax
import Complexity.Language.Verification.Entry
import Complexity.Language.Eval.CellSpec
import Complexity.Language.Heap.UpdatedView

/-!
# Capped excess in a borrowed cell

The caller computes a saturating difference, passes it to a selector and
reads back the stored result. Other views may overlap the destination.
-/

namespace Complexity.Language.Examples.CellTransform

open Ram.LanguageCompiler
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def cap (x : Nat) (limit : Nat) : Nat := do
    if x ≤ limit then
      return x
    else
      return limit

  def transform (xs : Buffer Nat) (i : Nat) (threshold : Nat) (limit : Nat) : Nat := do
    let x ← xs.get i
    let y ← cap (x - threshold) limit
    xs.set i y
    let stored ← xs.get i
    return stored

/-- The selector leaves the caller's read evidence valid. -/
theorem cap_total :
    Ops.cap_contract (fun _ _ _ => True)
      (fun x limit h v finish => v = min x limit ∧ finish = h) := by
  apply (Ops.cap_total_iff _ _).mpr
  intro x limit h _
  apply eval_of_triple
  rw [Ops.cap_eq]
  mvcgen <;> simp_all +zetaDelta [min_def]

/-- The readback determines the full updated view and the effect on every alias. -/
def transformed (a : Array Nat) (xs : Buffer .nat) (i threshold limit : Nat)
    (h : Heap) (v : Nat) (finish : Heap) : Prop :=
  ∃ hi : i < a.size, v = min (a[i] - threshold) limit ∧
    xs.CellUpdate h finish a i hi v ∧
    ∀ (ys : Buffer .nat) (b : Array Nat), ys.Contents h b →
      ys.Contents finish (xs.afterStore i v ys b)

/-- Any valid index suffices, even when the subtraction saturates at zero. -/
theorem transform_total (a : Array Nat) :
    Ops.transform_contract (fun xs i _ _ h => xs.Contents h a ∧ i < a.size)
      (transformed a) := by
  apply (Ops.transform_total_iff _ _).mpr
  rintro xs i threshold limit h ⟨seen, hi⟩
  apply eval_of_triple
  have loaded := seen.read hi
  have select := Ops.cap_spec cap_total
  rw [Ops.transform_eq]
  mvcgen_cells
  rename_i entry same
  subst entry
  refine ⟨_, loaded, ?_⟩
  mvcgen [select]
  refine ⟨trivial, ?_⟩
  intro v middle result unchanged
  subst middle
  mvcgen_cells
  refine ⟨_, loaded, ?_⟩
  intro finish written
  have update := Buffer.CellUpdate.of_write seen written
  mvcgen_cells
  refine ⟨_, update.read, ?_⟩
  mvcgen
  exact ⟨hi, result, update, fun _ _ obs => update.contents_after obs⟩

/-- Both branches of the selector are covered. -/
def capBudget := function_budget% Ops.program Ops.capId

/-- Includes the computed argument, call, store and readback. -/
def transformBudget := function_budget% Ops.program Ops.transformId using [capBudget]

/-- A single preloaded invocation realizes the observations and both step bounds. -/
theorem transform_by_budget {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs : Buffer .nat) (i threshold bound : Nat) (a : Array Nat) {h : Heap}
    (seen : xs.Contents h a) (hi : i < a.size) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Ops.program Ops.transformId 1 limit placement
      (Ops.transform_args xs i threshold bound) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Ops.program Ops.transformId 1 limit placement
        (Ops.transform_args xs i threshold bound) h entry,
      transformed a xs i threshold bound h outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ h.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ transformBudget.price.val ∧ outcome.result.steps ≤ transformBudget.steps :=
  transformBudget.execute_arena_covered launch (transform_total a) ⟨seen, hi⟩

end Complexity.Language.Examples.CellTransform
