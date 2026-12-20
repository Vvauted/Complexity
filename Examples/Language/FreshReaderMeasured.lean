/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.FreshFactoryMeasured
import Complexity.Computability.Ram.Compiler.Language.Program.Reservation
import Complexity.Computability.Ram.Compiler.Language.Program.Budget
import Complexity.Computability.Ram.Compiler.Language.Arena.CallBound
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Language.Heap.CellObservation
import Complexity.Program.IndexedTotal
import Complexity.Program.Syntax

/-!
# Measure a reader of freshly allocated storage

The constructor's measured return supplies the allocation cursor and
contents. The caller's source proof supplies the continuation at that
same result. Each successful read must observe one of the initialized
cells. The remaining branch prices are combined automatically.
-/

namespace Complexity.Language.Examples.FreshView

open Ram.LanguageCompiler Complexity.Program

/-- Run the typed reader on the length and initial cell value. -/
def sampleProgram : Complexity.Program (Nat × Nat) Nat := program% Reader.sample

/-- The input length determines whether the initialized value is observed. -/
theorem sampleProgram_correct :
    sampleProgram.Correct (fun _ => True) (fun x out => out = if x.1 = 0 then 0 else x.2) := by
  refine Complexity.Program.Correct.of_functionTotalAt (fun _ => sample_total) ?_ ?_
  · exact fun _ _ _ => trivial
  · exact fun _ _ value _ result => ⟨value, rfl, result⟩

private abbrev sampleCharge (n : Nat) : {bound : Nat //
    ∀ {w limit cursor v : Nat} {heap : Heap},
    n < 2 ^ w → v < 2 ^ w → cursor + n ≤ limit →
    ArenaReturns Reader.program w limit 1 Reader.sampleBody
      ⟨Reader.sample_args n v, heap⟩ cursor (cursor + n) bound} := ⟨_, by
  intro w limit cursor v heap nFits vFits capacity
  have total := FunctionTotal.wp sample_total (Reader.sample_args n v) heap trivial
  unfold ArenaReturns
  ram_source_arena_call measured using (fill_measured (heap := heap) nFits vFits capacity)
    carrying total as finish xs last steps observed fits nextTotal
    via Reader.imports.Factory.embedding
  rcases observed with ⟨rfl, charge, contents⟩
  have cells : ∀ value, finish.heap.read xs 0 = .ok value → value < 2 ^ w := by
    intro value read
    have same : value = v := (Array.mem_replicate.mp (contents.read_mem read)).2
    exact same.symm ▸ vFits
  ram_source_arena_walk using nextTotal as afterRead
  arena_call_bound using charge⟩

/-- Inferred body bound for the call, decision and selected path. -/
def sampleSteps (n : Nat) : Nat := (sampleCharge n).val

/-- The reader returns the sampled value and advances the arena cursor by `n`.
Calling the constructor needs one internal frame and room for all `n` cells.
The invocation bound includes initialization and the final halt. -/
theorem sample_execute {w limit cursor n v d : Nat} {heap : Heap}
    {placement : Nat → Ram.Word w} {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Reader.program Reader.sampleId d limit placement
      (Reader.sample_args n v) heap cursor entry)
    (depth : 1 ≤ d) (room : cursor + n ≤ limit) :
    ∃ outcome : FunctionArenaExecution Reader.program Reader.sampleId d limit placement
        (Reader.sample_args n v) heap entry,
      outcome.value = (if n = 0 then 0 else v) ∧ outcome.cursor = cursor + n ∧
      outcome.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl Reader.program)
        (lowerFunc Reader.program Reader.sampleId) (sampleSteps n + 2) + 1 := by
  ram_execute launch using (sampleCharge n).property, sample_total

/-- The computed suffix bound is independent of values, including at size zero. -/
theorem sampleSteps_affine (n : Nat) :
    sampleSteps n = 14 * n + sampleSteps 0 := by
  simp only [sampleSteps]
  rw [callCost_eq_add]
  conv => rhs; rhs; rw [callCost_eq_add]
  simp only [fillSteps, Nat.mul_zero, Nat.zero_add]
  ac_rfl

/-- The singleton metadata reservation stays live with the new buffer. -/
theorem sampleFootprint :
    sampleProgram.DepthFootprintBound 0 (fun _ => 1) (fun x => sampleSteps x.1)
      (fun x => RamInput.cursor x + x.1) := by
  refine DepthFootprintBound.of_reservation (last := fun x => RamInput.cursor x + x.1) ?_ ?_
  · rintro ⟨n, v⟩ _ w admitted
    apply RamInput.reserve_word admitted
    · change 1 ≤ 2 + 1
      decide
    · change n ∈ #[n] ++ RamInput.words v
      simp
  · rintro ⟨n, v⟩ _ w admitted
    apply (sampleCharge n).property (w := w) (v := v)
    all_goals first | exact le_rfl | ram_arguments using sampleProgram.args_fit admitted

/-- Length is a scalar input. Its numeric value determines the allocation,
even though the input itself always consists of just two words. -/
theorem sampleResources :
    sampleProgram.TimeSpaceOParsed some (fun _ => True) Prod.fst Prod.fst := by
  apply TimeSpaceOParsed.of_depth_bounds sampleFootprint
  · exact FramesFit.of_words (a := 0) (b := 1) (by simp)
  · exact fun _ _ _ _ => trivial
  · program_envelope =>
      rintro x _ ⟨⟩ _
      rw [sampleSteps_affine]
  · program_envelope =>
      rintro ⟨n, v⟩ _ ⟨⟩ _
      change 1 + n ≤ _
  · program_envelope =>
      rintro x _ ⟨⟩ _

end Complexity.Language.Examples.FreshView
