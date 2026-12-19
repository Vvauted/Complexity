/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.StaticBudget
import Complexity.Program.Syntax

/-!
# Pass expressions to a verified helper

A call can consume the result of an arithmetic expression directly.
Here `hour` passes elapsed minutes to the helper. The helper knows
nothing about start times. The source declaration generates both a
mathematical model and a theorem about the actual action on every heap.
-/

namespace ComplexityDocs.Verification.ComputedArguments

open Complexity.Language Ram.LanguageCompiler

source_program Direct where
  def hours (minutes : Nat) : Nat := do
    return minutes / 60

  def hour (start : Nat) (now : Nat) : Nat := do
    let whole ← hours (now - start)
    return whole % 24

/-- The argument uses natural subtraction, including before the start. -/
example (start now : Nat) :
    Direct.hour_model start now = (now - start) / 60 % 24 := rfl

/-- The action must be applied to the arguments in the same order.
The reversed order would clamp the difference to zero. -/
example (heap : Heap) : Direct.hour 10 1510 heap = Part.some (.ok 1, heap) := by
  fail_if_success exact Direct.hour_action_eq_native 1510 10 heap
  exact Direct.hour_action_eq_native 10 1510 heap

def clockProgram : Complexity.Program (Nat × Nat) Nat := program% Direct.hour

theorem clock_correct : clockProgram.Correct (fun _ => True)
    (fun x v => v = (x.2 - x.1) / 60 % 24) := by
  program_correct Direct.hour using fun _ _ => rfl

/-!
The call uses the computed argument. An execution equation about
a different argument does not justify this call. The compiler charges
the caller for evaluating the argument, then charges the actual helper.
-/

def conversion := function_budget% Direct.program Direct.hoursId
def clockBudget := function_budget% Direct.program Direct.hourId using [conversion]

example : clockProgram.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) :=
  Complexity.Program.TimeSpaceOParsed.of_staticBudget clock_correct clockBudget

end ComplexityDocs.Verification.ComputedArguments
