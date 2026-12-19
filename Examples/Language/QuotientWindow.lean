/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.StaticBudget
import Complexity.Program.Syntax

/-!
# Hour within a repeating 24-hour window

Timestamps count minutes. Before the start, natural subtraction clamps
elapsed time to zero. Each complete day resets the hour to zero.
-/

namespace Complexity.Language.Examples.QuotientWindow

open Ram.LanguageCompiler

source_program Ops where
  def hours (minutes : Nat) : Nat := do
    return minutes / 60

  def hour (start : Nat) (now : Nat) : Nat := do
    let elapsed := now - start
    let whole ← hours elapsed
    return whole % 24

/-- Only complete hours count. -/
theorem hours_total :
    Ops.hours_contract (fun _ _ => True)
      (fun minutes _ v _ => v = minutes / 60) :=
  FunctionTotal.consequence Ops.hours_total (fun _ _ h => h) (fun _ _ _ _ _ h => h.1)

/-- Reduce the helper's result modulo one day. -/
theorem hour_total :
    Ops.hour_contract (fun _ _ _ => True)
      (fun start now _ v _ => v = (now - start) / 60 % 24) :=
  FunctionTotal.consequence Ops.hour_total (fun _ _ h => h) (fun _ _ _ _ _ h => h.1)

/-- Input order is start time followed by observation time, both in minutes. -/
def hourProgram : Complexity.Program (Nat × Nat) Nat := program% Ops.hour

/-- The hour is defined for every pair of timestamps. -/
theorem hourProgram_correct :
    hourProgram.Correct (fun _ => True)
      (fun x v => v = (x.2 - x.1) / 60 % 24) := by
  program_correct Ops.hour using (fun _ _ => rfl)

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
