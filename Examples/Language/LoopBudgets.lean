/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ParsedResources
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Locals
import Complexity.Computability.Ram.Compiler.Language.Program.ScalarFootprint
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

private def testCost := fragment_cost% Visits.program Guard
private def workCost := fragment_cost% Visits.program Body

private def atRound (n i : Nat) : Locals := (i, i, n, ())

private theorem loop {w n : Nat} (heap : Heap) (fits : n < 2 ^ w) :
    ArenaMeasured Visits.program w 1 0 Code
      (fun finish control c steps =>
        (control = .normal ∧ View finish.locals = atRound n n ∧ c = 1) ∧
        steps ≤ whileSumBound (fun _ => testCost.val) (fun _ => workCost.val) 0 n)
      ⟨View.symm (atRound n 0), heap⟩ 1 := by
  refine ArenaMeasured.while_count_locals View n (atRound n)
    (fun _ => testCost.val) (fun _ => workCost.val) ?_ ?_ (Nat.zero_le n)
  · intro i h _ within
    refine testCost.with_bound ?_
    unfold atRound
    ram_source_locals Visits.count_loop1
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega | split <;> omega
  · intro i h _ active
    refine workCost.with_bound ?_
    unfold atRound
    ram_source_locals Visits.count_loop1
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega

/-- A loose constant covers the bindings and final return outside the loop. -/
private def budget (n : Nat) := whileLinearBound testCost.val workCost.val n + 100

private theorem measured : count.FootprintBound 0 0 budget (fun _ => 1) := by
  apply FootprintBound.of_nat
  intro n w _ fits
  change ArenaMeasured Visits.program w 1 0 Visits.countBody _ ⟨Visits.count_args n, _⟩ 1
  ram_source_arena_step
  refine (loop (Input.heap n) fits).continue_locals ?_
  intro finalHeap steps paid
  unfold atRound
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
