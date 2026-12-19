/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.PeakCompiled
import Examples.Language.PeakProgram
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayPrefix
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayInputResources
import Complexity.Computability.Ram.Compiler.Language.Program.DepthFootprint

/-!
# Interval maximum at all admitted word widths

Query work depends on the requested length. Counting the input reservation
requires the entire backing array, including cells outside the interval.
The body proof uses ceiling-logarithmic nesting. We first state the
physical bound with this depth intact, then publish the two linear
envelopes separately.
-/

namespace Complexity.Language.Examples.Peak

open Complexity.Program Complexity.BinarySplit Ram.LanguageCompiler

/-- Coarse linear estimate for absorbing the stack into the input scale.
The measured execution retains the actual logarithmic nesting bound. -/
private theorem depth_le (n : Nat) : depth n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

/-- Check under the exact initial heap reservation and retain all
recursive calls, even when the requested interval is empty. -/
theorem footprint :
    peakProgram.DepthFootprintBound 1 (fun x => depth x.2.2)
      (fun x => work toll x.2.2) RamInput.cursor eligible := by
  apply DepthFootprintBound.of_reserved
  · rintro ⟨a, lo, n⟩ _ w _
    exact arrayPrefix_empty_base a (lo, n) w rfl
  rintro ⟨a, lo, n⟩ legal w admitted
  have extra := width_extraBit (by decide : 1 ≤ 1) admitted
  have width : 2 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨fits, small⟩ := arrayPrefix_ranges admitted
  exact measured (lo := lo) (n := n) width (arrayPrefix_contents a (lo, n)) legal fits small

/-- A bound with the measured stack term before relaxing to linear space. -/
theorem runs {a : Array Nat} {lo n w : Nat} (legal : lo + n ≤ a.size)
    (admitted : width 1 (a, lo, n) ≤ w)
    (capacity : FunctionCapacity Divide.program Divide.peakId w (depth n)
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w)) :
    peakProgram.RunsWithin (a, lo, n) w (peakProgram.invocationBound (work toll n))
      (1 + a.size + peakProgram.frameBudget (depth n)) :=
  (footprint (a, lo, n) legal w admitted).runsWithin (width_base admitted) capacity

/-- Linear instruction bound in the selected length and linear physical
space in the full array. A single implementation constant handles code
and frame capacity on every eligible input. -/
theorem resources :
    peakProgram.TimeSpaceOParsed some eligible (fun x => x.2.2) (fun x => x.1.size) := by
  apply TimeSpaceOParsed.of_input_space footprint
  · exact fun x _ => arrayPrefix_size_le_words x.1 x.2
  · generalize toll = t
    program_envelope =>
      intro raw _
      have steps := work_le t raw.2.2
  · program_envelope =>
      rintro ⟨a, lo, n⟩ _
      rw [arrayPrefix_cursor]
      change 1 + a.size ≤ _
  · program_envelope =>
      intro raw ok
      have levels : depth raw.2.2 ≤ raw.1.size :=
        (depth_le _).trans (Nat.le_of_add_left_le ok)

end Complexity.Language.Examples.Peak
