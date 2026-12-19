/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Trim
import Complexity.Program.ParsedResources
import Complexity.Program.ParsedCorrect
import Complexity.Computability.Ram.Compiler.Language.Program.DepthFootprint

/-!
# Publishing the two-ended scan on array inputs

The registered array is preloaded. Its storage includes every input
cell even when both endpoints are nonzero and the first iteration
returns immediately. The scan needs no additional heap or nested calls.
-/

namespace Complexity.Language.Examples.Trim

open Complexity.Program Ram.LanguageCompiler

/-- The same buffer traversal at the standard array interface. -/
def scanProgram : Complexity.Program (Array Nat) Nat := program% Strip.width

/-- The original interval proof, independent of capacity and budgets. -/
theorem scanProgram_correct : scanProgram.Correct (fun _ => True) MinimumWidth := by
  intro a _
  obtain ⟨value, heap, evaluated, _, result⟩ :=
    FunctionTotal.iff_eval.mp (width_total a) (scanProgram.args a)
      (Input.heap a) (scanProgram.input_represented a)
  exact ⟨value, ⟨value, heap, evaluated, rfl⟩, result⟩

/-- The public parsers keep the invocation's input and output. -/
theorem scanProgram_correctParsed :
    scanProgram.CorrectParsed some some (fun _ => True) MinimumWidth :=
  Complexity.Program.correctParsed_some_some.mpr scanProgram_correct

/-- The existing body proof works under the exact initial reservation. -/
theorem footprint : scanProgram.DepthFootprintBound 0 (fun _ => 0)
    (fun a => (corePrice a.size).val) RamInput.cursor := by
  apply DepthFootprintBound.of_reserved
  · intro a _ w _ id _ _ _
    change (BitVec.ofNat w 1).toNat ≤ a.size + 1
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans (Nat.le_add_left _ _)
  intro a _ w admitted
  have base := width_base admitted
  have obs : (Input.args a).head.Contents (Input.heap a) a := scanProgram.input_represented a
  have fits : a.size < 2 ^ w := RamInput.fits a w base .here
  have small : ∀ i (hi : i < a.size), a[i] < 2 ^ w :=
    fun _ hi => ((RamInput.arena a w base).heapRep.read (obs.read hi)).2.2
  exact (corePrice a.size).property (ArrayFunction.width_pos base) obs rfl fits small

/-- The same rule covers a fixed-depth traversal and variable-depth
divide and conquer. Here the only stack reservation is the entry frame. -/
theorem resources : scanProgram.TimeSpaceOParsed some (fun _ => True) Array.size Array.size := by
  apply TimeSpaceOParsed.of_input_space footprint
  · exact fun _ _ => le_rfl
  · refine ⟨slope, (corePrice 0).val, ?_⟩
    intro a _
    have rate := invocationPrice_affine a.size
    simp only [invocationPrice, Ram.LocalCompiler.Function.callSteps_eq] at rate
    omega
  · program_envelope =>
      intro a _
      change a.size + 1 ≤ _
  · program_envelope

end Complexity.Language.Examples.Trim
