/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ChoiceProgram

/-!
# Clipping with two imported selections

Apply the lower bound first. The upper bound takes precedence when the
bounds are reversed.
-/

namespace Complexity.Language.Examples.Choice

open Ram.LanguageCompiler

source_program Bounds importing Ops where
  def clip (low : Nat) (x : Nat) (high : Nat) : Nat := do
    let raised ← Ops.choose true low x
    let clipped ← Ops.choose false raised high
    return clipped

/-- Arguments are the lower bound, input value and upper bound, in order. -/
def clipProgram : Complexity.Program (Nat × Nat × Nat) Nat := program% Bounds.clip

/-- Clipping terminates for all inputs, including reversed bounds. -/
theorem clipProgram_correct :
    clipProgram.Correct (fun _ => True)
      (fun a r => r = min (max a.1 a.2.1) a.2.2) := by
  program_correct Bounds.clip using fun low x high => by
    simp [Bounds.clip_model, Id.run, Id.instMonad, choose_eq]

example (low x high : Nat) (h : high < low) :
    clipProgram.Returns (low, x, high) high := by
  obtain ⟨_, result, rfl⟩ := clipProgram_correct (low, x, high) trivial
  simpa only [min_eq_right (h.le.trans (le_max_left low x))] using result

/-- A positive width accommodates the flag literals in the linked table. -/
theorem clip_ranges (w : Nat) (hw : 0 < w) :
    ∀ fn, RangePreserving w (Bounds.program.body fn) := by
  ram_source_ranges

end Complexity.Language.Examples.Choice
