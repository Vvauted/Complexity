/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ParsedTimeSpace
import Complexity.Computability.Ram.Compiler.Language.Program.Time

/-!
# Joint bounds from a measured program body

A single source cost proof suffices when the initial input reservation plus
the instruction bound fits the space target. Every new address must be touched
by an instruction. Use a direct footprint proof with `TimeSpaceOParsed.of_runs`
for smaller space classes, e.g. linear space and quadratic time.

The program always receives the raw input. The parsed value appears only in
the hypotheses of the proof. Correctness can be proved separately at any time.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler

universe u v z
variable {α : Type u} {β : Type v} {ι : Type z} [Input α] [Output β] [RamInput α]
variable {program : Complexity.Program α β}

/-- At a specific width, launch the measured function once. The conservative
space allowance includes the initial cursor and all invocation overheads. -/
theorem RunsWithin.of_measured {raw : α} {w depth bodyBound : Nat}
    (admitted : 1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth (RamInput.words raw) ≤ w)
    (capacity : FunctionCapacity program.source program.fn w depth
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w))
    (measured : ArenaMeasured program.source w (Ram.LanguageCompiler.ArrayFunction.heapLimit w)
      depth (program.source.body program.fn)
      (fun _ control _ steps => ∃ value, control = .returned value ∧ steps ≤ bodyBound)
      ⟨program.args raw, Input.heap raw⟩ (RamInput.cursor raw)) :
    program.RunsWithin raw w (program.invocationBound bodyBound)
      (RamInput.cursor raw + program.invocationBound bodyBound) := by
  obtain ⟨outcome, timed⟩ := execution_of_measured (program := program)
    admitted capacity measured
  exact outcome.runsWithin_of_steps timed

/-- Publish separate affine time and space envelopes from the actual source
body. Supply the body budget, its two mathematical comparisons, a measured
return. Use `ArenaMeasured.with_stmt_bound` to combine separate readiness and
structural cost proofs. Code size, a fixed call depth and the
outer invocation cost are handled here. The admitted width uses only the
original raw input and the declared time target, even for unequal targets. -/
theorem TimeSpaceOParsed.of_measured
    {parseInput : α → Option ι} {valid : ι → Prop} {timeGrowth spaceGrowth : ι → Nat}
    (depth overhead : Nat) (bodyBound : α → Nat)
    (timeSlope timeBase spaceSlope spaceBase : Nat)
    (measured : ∀ raw input, parseInput raw = some input → valid input →
      ∀ w, timeWidth overhead raw (timeGrowth input) ≤ w →
      ArenaMeasured program.source w (Ram.LanguageCompiler.ArrayFunction.heapLimit w) depth
        (program.source.body program.fn)
        (fun _ control _ steps => ∃ value, control = .returned value ∧ steps ≤ bodyBound raw)
        ⟨program.args raw, Input.heap raw⟩ (RamInput.cursor raw))
    (time : ∀ raw input, parseInput raw = some input → valid input →
      bodyBound raw ≤ timeSlope * timeGrowth input + timeBase)
    (space : ∀ raw input, parseInput raw = some input → valid input →
      RamInput.cursor raw + bodyBound raw ≤ spaceSlope * spaceGrowth input + spaceBase) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth := by
  let scale := max overhead (program.capacityOverhead depth)
  apply TimeSpaceOParsed.of_affine scale timeSlope (timeBase + program.invocationBound 0)
    spaceSlope (spaceBase + program.invocationBound 0)
  intro raw input parsed legal w admitted
  have smaller := (timeWidth_mono_overhead (Nat.le_max_left _ _) raw (timeGrowth input)).trans
    admitted
  have capacity := program.capacity_of_le depth (Nat.le_max_right _ _)
    ((width_le_timeWidth scale raw (timeGrowth input)).trans admitted)
  have run := RunsWithin.of_measured (program := program)
    (timeWidth_base admitted) capacity (measured raw input parsed legal w smaller)
  apply run.mono
  · rw [invocationBound_eq, ← Nat.add_assoc]
    exact Nat.add_le_add_right (time raw input parsed legal) _
  · rw [invocationBound_eq, ← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.add_le_add_right (space raw input parsed legal) _

end Complexity.Program
