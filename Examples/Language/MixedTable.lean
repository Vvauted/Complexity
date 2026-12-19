/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Budget
import Complexity.Language.Verification.Entry
import Complexity.Program.IndexedTotal
import Complexity.Program.Syntax
import Std.Tactic.Do

/-!
# Optional capped lookup in a mixed function table

Only the enabled branch reads the array. The lookup calls a second helper
to select a fitting word. An unrelated successor shares their program.
-/

namespace Complexity.Language.Examples.MixedTable

open Ram.LanguageCompiler
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def smaller (x : Nat) (y : Nat) : Nat := do
    if x ≤ y then
      return x
    else
      return y

  def successor (x : Nat) : Nat := do
    return x + 1

  def capped (xs : Buffer Nat) (i : Nat) (cap : Nat) : Nat := do
    let x ← xs.get i
    let y ← smaller x cap
    return y

  def query (xs : Buffer Nat) (i : Nat) (cap : Nat) (enabled : Bool) : Nat := do
    if enabled then
      let y ← capped xs i cap
      return y
    else
      return cap

/-- The selector returns the smaller operand on any heap. -/
theorem smaller_total :
    Ops.smaller_contract (fun _ _ _ => True)
      (fun x y _ v _ => v = min x y) := by
  apply (Ops.smaller_total_iff _ _).mpr
  intro x y h _
  apply eval_of_triple
  rw [Ops.smaller_eq]
  mvcgen <;> simp_all +zetaDelta [min_def]

/-- The lookup reads one cell and passes its value to the selector. -/
theorem capped_total (a : Array Nat) :
    Ops.capped_contract (fun xs i _ h => xs.Contents h a ∧ i < a.size)
      (fun _ i cap _ v _ => v = min (a.getD i cap) cap) := by
  apply (Ops.capped_total_iff _ _).mpr
  rintro xs i cap h ⟨obs, hi⟩
  apply eval_of_triple
  have select := Ops.smaller_spec smaller_total
  rw [Ops.capped_eq]
  mvcgen [select]
  rename_i entry same
  subst entry
  refine ⟨a, hi, obs, ?_⟩
  mvcgen [select]
  simp only [true_and]
  intro v finish result
  mvcgen
  simpa [Array.getD, hi] using result

/-- No index premise is needed on the disabled path. -/
theorem query_total (a : Array Nat) :
    Ops.query_contract (fun xs i _ enabled h => xs.Contents h a ∧ (enabled → i < a.size))
      (fun _ i cap enabled _ v _ => v = if enabled then min (a.getD i cap) cap else cap) := by
  apply (Ops.query_total_iff _ _).mpr
  rintro xs i cap enabled h ⟨obs, hi⟩
  apply eval_of_triple
  have lookup := Ops.capped_spec (capped_total a)
  rw [Ops.query_eq]
  cases enabled <;> simp <;> mvcgen [lookup]
  rename_i entry same
  subst entry
  refine ⟨⟨obs, hi⟩, ?_⟩
  intro v finish result
  simpa using result

/-- Preloaded array, index, cap and enable flag. -/
def queryProgram : Complexity.Program (Array Nat × Nat × Nat × Bool) Nat := program% Ops.query

/-- Only an enabled lookup requires an in-bounds index. -/
def legal (x : Array Nat × Nat × Nat × Bool) : Prop := x.2.2.2 → x.2.1 < x.1.size

/-- The result is capped on a read and equals the cap otherwise. -/
theorem queryProgram_correct :
    queryProgram.Correct legal (fun x v =>
      v = if x.2.2.2 then min (x.1.getD x.2.1 x.2.2.1) x.2.2.1 else x.2.2.1) := by
  refine Complexity.Program.Correct.of_functionTotalAt (fun x => query_total x.1) ?_ ?_
  · intro x valid rep
    exact ⟨rep.1, valid⟩
  · intro x _ v _ result
    exact ⟨v, rfl, result⟩

example : queryProgram.Returns (#[], 0, 7, false) 7 := by
  obtain ⟨_, run, rfl⟩ := queryProgram_correct (#[], 0, 7, false) (by unfold legal; decide)
  exact run

example : ¬ legal (#[], 0, 7, true) := by unfold legal; decide

example : queryProgram.Returns (#[9, 3], 1, 7, true) 3 := by
  obtain ⟨_, run, rfl⟩ := queryProgram_correct (#[9, 3], 1, 7, true) (by unfold legal; decide)
  exact run

/-- Cost of the branching selector. -/
def smallerBudget := function_budget% Ops.program Ops.smallerId

/-- The read and the call to the selector. -/
def cappedBudget := function_budget% Ops.program Ops.cappedId using [smallerBudget]

/-- Uniform bound covering both the bypass and the nested lookup. -/
def queryBudget := function_budget% Ops.program Ops.queryId using [cappedBudget]

example : queryBudget.nesting.val = 2 := rfl

/-- The unrelated arithmetic body prevents a whole-table certificate at every width. -/
theorem not_all_ranges (w : Nat) : ¬ (∀ fn, RangePreserving w (Ops.program.body fn)) := by
  intro allBodies
  have bad := allBodies Ops.successorId
  change RangePreserving w Ops.successorBody at bad
  simp [RangePreserving, PrimBounded, Ops.successorBody] at bad

/-- The unused successor remains in the compiled table. The static cover
contains only the query, the lookup and the selector. The input occupies
one reserved word plus the actual array, including the disabled path. -/
theorem query_resources :
    queryProgram.TimeSpaceOParsed some legal (fun _ => 1) (fun x => x.1.size) := by
  refine Complexity.Program.TimeSpaceOParsed.of_coveredBudget queryProgram_correct queryBudget ?_
  refine ⟨1, 1, fun x _ => ?_⟩
  change 1 + x.1.size ≤ 1 * x.1.size + 1
  simp [Nat.add_comm]

end Complexity.Language.Examples.MixedTable
