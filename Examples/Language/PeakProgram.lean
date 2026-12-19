/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Peak
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayInput
import Complexity.Program.ParsedCorrect
import Complexity.Program.Syntax

/-!
# Interval maximum on a preloaded array

The borrowed buffer covers the entire array. The two scalar arguments
select an interval within it, including an empty interval at the end.
The source contract applies independently of machine width or budgets.
-/

namespace Complexity.Language.Examples.Peak

/-- Select the existing recursive entry with its original three arguments. -/
def peakProgram : Complexity.Program (Array Nat × Nat × Nat) Nat := program% Divide.peak

/-- The half-open interval starting at the offset fits in the supplied array. -/
def eligible (x : Array Nat × Nat × Nat) : Prop := x.2.1 + x.2.2 ≤ x.1.size

/-- The actual invocation returns the maximum of the requested interval. -/
theorem peakProgram_correct :
    peakProgram.Correct eligible (fun x v => IsPeak x.1 x.2.1 x.2.2 v) := by
  intro x legal
  obtain ⟨value, heap, evaluated, _, result⟩ :=
    FunctionTotal.iff_eval.mp (peak_total x.1) (peakProgram.args x)
      (Complexity.Program.Input.heap x) ⟨(peakProgram.input_represented x).1, legal⟩
  exact ⟨value, ⟨value, heap, evaluated, rfl⟩, result⟩

/-- Both parsers keep the input and output of the same invocation. -/
theorem peakProgram_correctParsed :
    peakProgram.CorrectParsed some some eligible (fun x v => IsPeak x.1 x.2.1 x.2.2 v) :=
  Complexity.Program.correctParsed_some_some.mpr peakProgram_correct

example : Complexity.Program.RamInput (Array Nat × Nat × Nat) := inferInstance

-- Larger values on either side of the interval do not enter the maximum.
example : peakProgram.Returns (#[9, 2, 5, 8], 1, 2) 5 := by
  obtain ⟨v, returned, result⟩ :=
    peakProgram_correct (#[9, 2, 5, 8], 1, 2) (by unfold eligible; decide)
  change IsPeak #[9, 2, 5, 8] 1 2 v at result
  have lower : 5 ≤ v := result.upper 2 (by decide) (by decide)
  obtain ⟨i, low, high, hit⟩ := result.attained (by decide)
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · change v = 2 at hit
    omega
  · change v = 5 at hit
    exact hit ▸ returned

-- This also covers an empty array.
example (a : Array Nat) : peakProgram.Returns (a, a.size, 0) 0 := by
  obtain ⟨v, returned, result⟩ := peakProgram_correct (a, a.size, 0) (Nat.le_refl _)
  exact result.empty rfl ▸ returned

-- Even an empty interval must start at or before the end.
example : ¬ eligible (#[4, 7], 3, 0) := by unfold eligible; decide

-- Dropping the range premise would require a maximum outside the array.
example : ¬ peakProgram.CorrectParsed some some (fun _ => True)
    (fun x v => IsPeak x.1 x.2.1 x.2.2 v) := by
  intro allInputs
  obtain ⟨_, _, _, _, result⟩ := allInputs (#[4, 7], 1, 2) _ rfl trivial
  exact (by decide : ¬ 1 + 2 ≤ 2) result.inBounds

end Complexity.Language.Examples.Peak
