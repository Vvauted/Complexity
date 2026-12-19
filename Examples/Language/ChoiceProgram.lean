/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Program.Syntax

/-!
# Choosing an extremum

Only the maximum branch invokes the helper. Both branches return an input
word, so the compiled program needs no arithmetic headroom.
-/

namespace Complexity.Language.Examples.Choice

open Ram.LanguageCompiler

source_program Ops where
  def larger (x : Nat) (y : Nat) : Nat := do
    let mut best := x
    if x < y then
      best := y
    return best

  def choose (high : Bool) (x : Nat) (y : Nat) : Nat := do
    let mut best := x
    if high then
      let z ← larger x y
      best := z
    else
      if y < x then
        best := y
    return best

/-- Direct entry with one flag and two natural arguments. -/
def choiceProgram : Complexity.Program (Bool × Nat × Nat) Nat := program% Ops.choose

/-- The generated model selects the larger argument under a true flag. -/
theorem choose_eq (high : Bool) (x y : Nat) :
    Ops.choose_model high x y = if high then max x y else min x y := by
  cases high <;>
    simp [Ops.choose_model, Ops.larger_model, Id.run, Id.instMonad, max_def, min_def] <;>
    (repeat' split) <;> omega

/-- Every input terminates and returns the requested extremum. -/
theorem choiceProgram_correct :
    choiceProgram.Correct (fun _ => True)
      (fun a r => r = if a.1 then max a.2.1 a.2.2 else min a.2.1 a.2.2) := by
  program_correct Ops.choose using choose_eq

/-- Compiler-derived bounds for the maximum helper. -/
def helperBudget := function_budget% Ops.program Ops.largerId

/-- The caller reuses the helper's instruction and nesting bounds. -/
def choiceBudget := function_budget% Ops.program Ops.chooseId using [helperBudget]

example : choiceBudget.nesting.val = 1 := rfl

/-- Neither body introduces a word literal, so the structural check is width-independent. -/
theorem choice_ranges (w : Nat) :
    ∀ fn, RangePreserving w (Ops.program.body fn) := by
  ram_source_ranges

source_program Arithmetic where
  def bump (x : Nat) : Nat := do
    return x + 1

-- Even a fitting literal does not certify the sum.
example (w : Nat) :
    ¬ (∀ fn, RangePreserving w (Arithmetic.program.body fn)) := by
  intro allBodies
  have bad := allBodies Arithmetic.bumpId
  simp [RangePreserving, PrimBounded, Arithmetic.program, Arithmetic.bumpBody] at bad

end Complexity.Language.Examples.Choice
