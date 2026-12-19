/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.StaticBudget
import Complexity.Language.Verification.Entry
import Complexity.Program.IndexedTotal
import Complexity.Program.Syntax
import Std.Tactic.Do

/-!
# Hour within a repeating 24-hour window

Timestamps count minutes. Before the start, natural subtraction clamps
elapsed time to zero. Each complete day resets the hour to zero.
-/

namespace Complexity.Language.Examples.QuotientWindow

open Ram.LanguageCompiler
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def hours (start : Nat) (now : Nat) : Nat := do
    let elapsed := now - start
    return elapsed / 60

  def hour (start : Nat) (now : Nat) : Nat := do
    let whole ← hours start now
    return whole % 24

/-- Only complete hours count. -/
theorem hours_total :
    Ops.hours_contract (fun _ _ _ => True)
      (fun start now _ v _ => v = (now - start) / 60) := by
  apply (Ops.hours_total_iff _ _).mpr
  intro start now h _
  apply eval_of_triple
  rw [Ops.hours_eq]
  mvcgen

/-- Reduce the helper's result modulo one day. -/
theorem hour_total :
    Ops.hour_contract (fun _ _ _ => True)
      (fun start now _ v _ => v = (now - start) / 60 % 24) := by
  apply (Ops.hour_total_iff _ _).mpr
  intro start now h _
  apply eval_of_triple
  have whole := Ops.hours_spec hours_total
  rw [Ops.hour_eq]
  mvcgen [whole]
  simp only [true_and]
  intro v finish result
  subst v
  mvcgen

/-- Input order is start time followed by observation time, both in minutes. -/
def hourProgram : Complexity.Program (Nat × Nat) Nat := program% Ops.hour

/-- The hour is defined for every pair of timestamps. -/
theorem hourProgram_correct :
    hourProgram.Correct (fun _ => True)
      (fun x v => v = (x.2 - x.1) / 60 % 24) := by
  refine Complexity.Program.Correct.of_functionTotalAt (fun _ => hour_total) ?_ ?_
  · intro _ _ _
    trivial
  · intro _ _ v _ result
    exact ⟨v, rfl, result⟩

/-- Times at or before the start give hour zero. -/
theorem hourProgram_of_le {start now : Nat} (h : now ≤ start) :
    hourProgram.Returns (start, now) 0 := by
  obtain ⟨_, run, rfl⟩ := hourProgram_correct (start, now) trivial
  simpa [Nat.sub_eq_zero_of_le h] using run

example : hourProgram.Returns (10, 1510) 1 := by
  obtain ⟨_, run, rfl⟩ := hourProgram_correct (10, 1510) trivial
  exact run

/-- Compiler budget for converting minutes to whole hours. -/
def hoursBudget := function_budget% Ops.program Ops.hoursId

/-- The caller's budget includes the conversion call. -/
def hourBudget := function_budget% Ops.program Ops.hourId using [hoursBudget]

example : hourBudget.nesting.val = 1 := rfl

/-- The automatic check sizes both constants across the call. At every
admitted width the result has constant time and constant total space. -/
theorem hour_resources :
    hourProgram.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) :=
  Complexity.Program.TimeSpaceOParsed.of_staticBudget hourProgram_correct hourBudget

end Complexity.Language.Examples.QuotientWindow
