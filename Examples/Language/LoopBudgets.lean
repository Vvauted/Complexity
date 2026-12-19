/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ParsedResources
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Sum
import Complexity.Computability.Ram.Compiler.Language.LocalsTactic

/-!
# Counting visits with a constant physical footprint

This scalar program visits each index exactly once. Its mathematical model
is a fold. A separate measurement tracks both of the changing coordinates
and the reserved allocator cell. Memory includes the actual entry frame.

`resources.runs_correct correct` combines both results for one halted invocation.
-/

namespace Complexity.Examples.Counted
open Language Program Ram.LanguageCompiler

source_program Visits where
  def count (n : Nat) : Nat := do
    let mut acc := 0
    for i in [0:n] do
      acc := acc + 1
    return acc

def count : Complexity.Program Nat Nat := program% Visits.count

private theorem count_eq (n : Nat) : Visits.count_model n = n := by
  have fold (xs : List Nat) (a : Nat) :
      xs.foldl (fun acc _ => acc + 1) a = a + xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons i xs ih => rw [List.foldl_cons, ih, List.length_cons]; omega
  change (List.range' 0 ((n - 0 + 1 - 1) / 1)).foldl (fun acc _ => acc + 1) 0 = n
  rw [fold]
  simp

/-- The returned count equals the input even when the range is empty. -/
theorem correct : count.CorrectParsed some some (fun _ => True) (fun n r => r = n) := by
  have raw : count.Correct (fun _ => True) (fun n r => r = n) := by
    program_correct Visits.count using count_eq
  intro rawInput input parsed _
  cases Option.some.inj parsed
  obtain ⟨result, returned, same⟩ := raw rawInput trivial
  exact ⟨result, result, returned, rfl, same⟩

open Visits.count_loop1 StmtCostBound

private def testCost : { bound : Nat // ∀ w limit depth state,
    StmtArenaCostBound Visits.program w limit depth Guard state bound } := by
  ram_source_arena_cost

private def workCost : { bound : Nat // ∀ w limit depth state,
    StmtArenaCostBound Visits.program w limit depth Body state bound } := by
  ram_source_arena_cost

private def running (n i : Nat) (locals : Locals) (_ : Heap) (cursor : Nat) : Prop :=
  locals = (i, i, n, ()) ∧ cursor = 1

private theorem loop {w n : Nat} (heap : Heap) (fits : n < 2 ^ w) :
    ArenaMeasured Visits.program w 1 0 Code
      (fun finish control finalCursor steps =>
        (control = .normal ∧ running n n (View finish.locals) finish.heap finalCursor) ∧
        steps ≤ whileSumBound (fun _ => testCost.val) (fun _ => workCost.val) 0 n)
      ⟨View.symm (0, 0, n, ()), heap⟩ 1 := by
  refine ArenaMeasured.while_count_sum View n (running n)
    (fun _ => testCost.val) (fun _ => workCost.val) ?_ ?_ (Nat.zero_le n) ?_
  · rintro i _ _ _ within ⟨rfl, rfl⟩
    refine ArenaMeasured.with_bound ?_ (testCost.property w 1 0 _)
    ram_source_locals Visits.count_loop1
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega | split <;> omega
  · rintro i _ _ _ active ⟨rfl, rfl⟩
    refine ArenaMeasured.with_bound ?_ (workCost.property w 1 0 _)
    ram_source_locals Visits.count_loop1
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega
  · rw [Equiv.apply_symm_apply]
    exact ⟨rfl, rfl⟩

/-- A loose constant covers the bindings and final return outside the loop. -/
private def budget (n : Nat) := whileLinearBound testCost.val workCost.val n + 100

private theorem measured : count.FootprintBound 0 0 budget (fun _ => 1) := by
  intro n _ w admitted
  have base := Program.width_base admitted
  have fits : n < 2 ^ w := RamInput.fits n w base .here
  have input := RamInput.arena n w base
  refine ⟨input.cursor_le, ?_, ?_⟩
  · exact ⟨HeapRep.empty _ _ _, input.cursor_pos, Nat.le_refl 1,
      input.cursor_le.trans_lt input.limit_lt, input.cursor_eq, input.storedReserved⟩
  · have rounds := loop (Input.heap n) fits
    change ArenaMeasured Visits.program w 1 0 Visits.countBody _ ⟨Visits.count_args n, _⟩ 1
    ram_source_arena_step
    refine rounds.mono_post ?_
    rintro ⟨locals, finalHeap⟩ _ _ steps ⟨⟨rfl, finalLocals, rfl⟩, paid⟩
    change View locals = _ at finalLocals
    rw [← View.symm_apply_apply locals, finalLocals]
    ram_source_locals Visits.count_loop1
    ram_source_arena_step
    rw [whileSumBound_const, Nat.sub_zero] at paid
    simp only [budget, primCodeSize, fieldCount]
    omega

/-- Linear time and constant physical space on the same implementation. -/
theorem resources :
    count.TimeSpaceOParsed some (fun _ => True) id (fun _ => 1) := by
  program_footprint measured =>
    intro raw input parsed _
    cases Option.some.inj parsed
    simp (config := { failIfUnchanged := false }) only [budget, whileLinearBound, id_eq]

end Complexity.Examples.Counted
