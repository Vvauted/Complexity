/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ParsedSpace
import Complexity.Computability.Ram.Compiler.Language.Program.TimeSpace
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Parsed adapters for joint public resource contracts

The public joint contract derives its uniform word scale from the declared
time target and raw input, never from the space target or fitted cost envelope.
These interfaces transport author-fixed parsers. They observe raw
inputs/outputs; no decoded advice or second program is loaded.
Space keeps the library's input-seeded physical footprint, not capacity or
peak-live storage. These invocation contracts are not a Session composition rule.

Prove `RunsWithin` for one raw input and width, then use
`TimeSpaceOParsed.of_affine` or `TimeSpaceBoundParsed.of_runs` to publish the
bounds on decoded inputs. The former chooses uniform envelopes before seeing
the input. The latter requires input admission at the specified width.
-/

namespace Complexity.Program

universe u v w z
variable {α : Type u} {β : Type v} {ι : Type w} {ο : Type z}
variable [Input α] [Output β] [RamInput α]

/-- Discharge input admission from bounds on the length and every word of the
registered raw representation. The remaining inequality uses only the two
limits and the chosen width policy. Code and stack capacity remain separate. -/
theorem width_le_of_word_bounds {raw : α} {lengthBound valueBound overhead wordWidth : Nat}
    (size : (RamInput.words raw).size ≤ lengthBound)
    (values : ∀ value ∈ (RamInput.words raw).toList, value ≤ valueBound)
    (fits : (overhead + 1) * (Nat.log2 (lengthBound + valueBound + 2) + 2) ≤ wordWidth) :
    width overhead raw ≤ wordWidth := by
  have maximum : Ram.LanguageCompiler.ArrayFunction.inputMax (RamInput.words raw) ≤
      valueBound := by
    unfold Ram.LanguageCompiler.ArrayFunction.inputMax
    cases found : (RamInput.words raw).toList.max? with
    | none => exact Nat.zero_le _
    | some value => exact values value (List.max?_mem found)
  have scale := Nat.add_le_add_right (Nat.add_le_add size maximum) 2
  have logs := (Nat.le_log2 (by omega : lengthBound + valueBound + 2 ≠ 0)).mpr
    ((Nat.log2_self_le (n := (RamInput.words raw).size +
      Ram.LanguageCompiler.ArrayFunction.inputMax (RamInput.words raw) + 2) (by omega)).trans scale)
  refine le_trans ?_ fits
  unfold width Language.ArrayFunction.width Ram.LanguageCompiler.ArrayFunction.inputWordWidth
  exact Nat.mul_le_mul_left _ (by omega)

/-- One successful invocation within both caps. The call depth is a proof
witness. Width admission belongs to the surrounding resource contract. -/
def RunsWithin (program : Complexity.Program α β) (raw : α)
    (wordWidth timeBudget spaceBudget : Nat) : Prop :=
  ∃ depth, ∃ execution : program.Execution raw wordWidth depth,
    execution.result.steps ≤ timeBudget ∧ execution.spaceWords ≤ spaceBudget

/-- Package the instruction count and physical footprint of the same execution. -/
theorem Execution.runsWithin {program : Complexity.Program α β} {raw : α}
    {wordWidth depth timeBudget spaceBudget : Nat}
    (execution : program.Execution raw wordWidth depth)
    (timed : execution.result.steps ≤ timeBudget)
    (spaced : execution.spaceWords ≤ spaceBudget) :
    program.RunsWithin raw wordWidth timeBudget spaceBudget :=
  ⟨depth, execution, timed, spaced⟩

/-- When the input reservation plus the instruction bound fits the space
budget, charge at most one additional physical word per step. -/
theorem Execution.runsWithin_of_steps {program : Complexity.Program α β} {raw : α}
    {wordWidth depth timeBudget : Nat}
    (execution : program.Execution raw wordWidth depth)
    (timed : execution.result.steps ≤ timeBudget) :
    program.RunsWithin raw wordWidth timeBudget (RamInput.cursor raw + timeBudget) :=
  execution.runsWithin timed
    (execution.spaceWords_le_input_add_steps.trans (Nat.add_le_add_left timed _))

/-- Weaken the caps independently, retaining the actual run and its width. -/
theorem RunsWithin.mono {program : Complexity.Program α β} {raw : α}
    {wordWidth timeBudget spaceBudget timeBudget' spaceBudget' : Nat}
    (run : program.RunsWithin raw wordWidth timeBudget spaceBudget)
    (timed : timeBudget ≤ timeBudget') (spaced : spaceBudget ≤ spaceBudget') :
    program.RunsWithin raw wordWidth timeBudget' spaceBudget' := by
  obtain ⟨depth, execution, ht, hs⟩ := run
  exact execution.runsWithin (ht.trans timed) (hs.trans spaced)

/-- The public same-execution contract through a fixed mathematical parser. -/
abbrev TimeSpaceOParsed (program : Complexity.Program α β)
    (parseInput : α → Option ι) (valid : ι → Prop)
    (timeGrowth spaceGrowth : ι → Nat) : Prop :=
  program.TimeSpaceOOn (fun raw => ∃ input, parseInput raw = some input ∧ valid input)
    (fun raw => ((parseInput raw).map timeGrowth).getD 0)
    (fun raw => ((parseInput raw).map spaceGrowth).getD 0)

/-- Publish two uniform envelopes from pointwise runs. The decoded time target
sets admission even when a fitted envelope is much larger. -/
theorem TimeSpaceOParsed.of_runs {program : Complexity.Program α β}
    {parseInput : α → Option ι} {valid : ι → Prop} {timeGrowth spaceGrowth : ι → Nat}
    {overhead : Nat} {timeBound spaceBound : Nat → Nat}
    (runs : ∀ raw input, parseInput raw = some input → valid input →
      ∀ wordWidth, timeWidth overhead raw (timeGrowth input) ≤ wordWidth →
        program.RunsWithin raw wordWidth (timeBound (timeGrowth input))
          (spaceBound (spaceGrowth input)))
    (timeAsymptotic : Asymptotics.IsBigO Filter.atTop
      (fun n => (timeBound n : ℝ)) (fun n => (n : ℝ)))
    (spaceAsymptotic : Asymptotics.IsBigO Filter.atTop
      (fun n => (spaceBound n : ℝ)) (fun n => (n : ℝ))) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth := by
  refine ⟨overhead, timeBound, spaceBound, timeAsymptotic, spaceAsymptotic, ?_⟩
  rintro raw ⟨input, parsed, legal⟩
  simpa only [parsed, Option.map_some, Option.getD_some, RunsWithin] using
    runs raw input parsed legal

private theorem isBigO_affine (slope base : Nat) :
    Asymptotics.IsBigO Filter.atTop (fun n : Nat => ((slope * n + base : Nat) : ℝ))
      (fun n => (n : ℝ)) := by
  have linear := (Asymptotics.isBigO_refl (fun n : Nat => (n : ℝ))
    Filter.atTop).const_mul_left (slope : ℝ)
  have fixed : Asymptotics.IsBigO Filter.atTop
      (fun _ : Nat => (base : ℝ)) (fun n => (n : ℝ)) :=
    (Asymptotics.isLittleO_const_id_atTop (base : ℝ)).isBigO.natCast_atTop
  simpa only [Nat.cast_add, Nat.cast_mul] using linear.add fixed

/-- Publish independent affine envelopes with global natural coefficients.
The intercepts cover fixed costs even on inputs where a target is zero. -/
theorem TimeSpaceOParsed.of_affine {program : Complexity.Program α β}
    {parseInput : α → Option ι} {valid : ι → Prop} {timeGrowth spaceGrowth : ι → Nat}
    (overhead timeSlope timeBase spaceSlope spaceBase : Nat)
    (runs : ∀ raw input, parseInput raw = some input → valid input →
      ∀ wordWidth, timeWidth overhead raw (timeGrowth input) ≤ wordWidth →
        program.RunsWithin raw wordWidth (timeSlope * timeGrowth input + timeBase)
          (spaceSlope * spaceGrowth input + spaceBase)) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth :=
  TimeSpaceOParsed.of_runs (overhead := overhead)
    (timeBound := fun n => timeSlope * n + timeBase)
    (spaceBound := fun n => spaceSlope * n + spaceBase)
    runs (isBigO_affine timeSlope timeBase) (isBigO_affine spaceSlope spaceBase)

/-- Preserve existing stronger input-width certificates without redefining them. -/
theorem TimeSpaceOParsed.of_time_space {program : Complexity.Program α β}
    {parseInput : α → Option ι} {valid : ι → Prop} {timeGrowth spaceGrowth : ι → Nat}
    (time : program.TimeOParsed parseInput valid timeGrowth)
    (space : program.SpaceOParsed parseInput valid spaceGrowth) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth :=
  TimeSpaceOOn.of_time_space time space

/-- Restrict legal decoded inputs while keeping the same target word scale. -/
theorem TimeSpaceOParsed.mono_valid {program : Complexity.Program α β}
    {parseInput : α → Option ι} {valid valid' : ι → Prop}
    {timeGrowth spaceGrowth : ι → Nat}
    (bounds : program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth)
    (inputs : ∀ input, valid' input → valid input) :
    program.TimeSpaceOParsed parseInput valid' timeGrowth spaceGrowth := by
  apply TimeSpaceOOn.mono_valid bounds
  rintro raw ⟨input, parsed, legal⟩
  exact ⟨input, parsed, inputs input legal⟩

/-- Both envelopes and the decoded answer describe one actual execution at
every time-admitted width. Source correctness remains budget independent. -/
theorem TimeSpaceOParsed.runs_correct {program : Complexity.Program α β}
    {parseInput : α → Option ι} {parseOutput : β → Option ο}
    {valid : ι → Prop} {post : ι → ο → Prop} {timeGrowth spaceGrowth : ι → Nat}
    (bounds : program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth)
    (correct : program.CorrectParsed parseInput parseOutput valid post) :
    ∃ overhead : Nat, ∃ timeBound spaceBound : Nat → Nat,
      Asymptotics.IsBigO Filter.atTop (fun n => (timeBound n : ℝ)) (fun n => (n : ℝ)) ∧
      Asymptotics.IsBigO Filter.atTop (fun n => (spaceBound n : ℝ)) (fun n => (n : ℝ)) ∧
      ∀ raw input, parseInput raw = some input → valid input →
        ∀ wordWidth, timeWidth overhead raw (timeGrowth input) ≤ wordWidth →
          ∃ depth, ∃ execution : program.Execution raw wordWidth depth,
            (∃ output answer, execution.Represents output ∧
              parseOutput output = some answer ∧ post input answer) ∧
            execution.result.steps ≤ timeBound (timeGrowth input) ∧
              execution.spaceWords ≤ spaceBound (spaceGrowth input) := by
  obtain ⟨overhead, timeBound, spaceBound, timeAsymptotic, spaceAsymptotic, runs⟩ := bounds
  refine ⟨overhead, timeBound, spaceBound, timeAsymptotic, spaceAsymptotic, ?_⟩
  intro raw input parsed legal wordWidth admitted
  have admitted' : timeWidth overhead raw (((parseInput raw).map timeGrowth).getD 0) ≤
      wordWidth := by
    simpa only [parsed, Option.map_some, Option.getD_some] using admitted
  obtain ⟨depth, execution, timed, spaced⟩ :=
    runs raw ⟨input, parsed, legal⟩ wordWidth admitted'
  refine ⟨depth, execution, correct.post_of_execution parsed legal execution, ?_, ?_⟩
  · simpa only [parsed, Option.map_some, Option.getD_some] using timed
  · simpa only [parsed, Option.map_some, Option.getD_some] using spaced

/-- Exact author-fixed budgets through a fixed parser, without asymptotic
coefficients. Width admission remains an obligation on every legal raw input. -/
abbrev TimeSpaceBoundParsed (program : Complexity.Program α β)
    (parseInput : α → Option ι) (valid : ι → Prop) (wordWidth : Nat)
    (timeBudget spaceBudget : ι → Nat) : Prop :=
  program.TimeSpaceBound (fun raw => ∃ input, parseInput raw = some input ∧ valid input)
    wordWidth (fun raw => ((parseInput raw).map timeBudget).getD 0)
    (fun raw => ((parseInput raw).map spaceBudget).getD 0)

/-- Prove admission and both concrete bounds together for each accepted input.
Admission is a conclusion, so inputs too large for this width cannot be skipped. -/
theorem TimeSpaceBoundParsed.of_runs {program : Complexity.Program α β}
    {parseInput : α → Option ι} {valid : ι → Prop} {wordWidth : Nat}
    {timeBudget spaceBudget : ι → Nat}
    (runs : ∀ raw input, parseInput raw = some input → valid input →
      width 0 raw ≤ wordWidth ∧
        program.RunsWithin raw wordWidth (timeBudget input) (spaceBudget input)) :
    program.TimeSpaceBoundParsed parseInput valid wordWidth timeBudget spaceBudget := by
  rintro raw ⟨input, parsed, legal⟩
  obtain ⟨admitted, run⟩ := runs raw input parsed legal
  refine ⟨admitted, ?_⟩
  simpa only [parsed, Option.map_some, Option.getD_some, RunsWithin] using run

/-- Restrict the decoded domain and increase the two concrete caps independently.
The width and the raw execution stay fixed. -/
theorem TimeSpaceBoundParsed.mono {program : Complexity.Program α β}
    {parseInput : α → Option ι} {valid valid' : ι → Prop} {wordWidth : Nat}
    {timeBudget spaceBudget timeBudget' spaceBudget' : ι → Nat}
    (bounds : program.TimeSpaceBoundParsed parseInput valid wordWidth timeBudget spaceBudget)
    (inputs : ∀ input, valid' input → valid input)
    (times : ∀ input, valid' input → timeBudget input ≤ timeBudget' input)
    (spaces : ∀ input, valid' input → spaceBudget input ≤ spaceBudget' input) :
    program.TimeSpaceBoundParsed parseInput valid' wordWidth timeBudget' spaceBudget' := by
  apply TimeSpaceBound.mono bounds
  · rintro raw ⟨input, parsed, legal⟩
    exact ⟨input, parsed, inputs input legal⟩
  · rintro raw ⟨input, parsed, legal⟩
    simpa only [parsed, Option.map_some, Option.getD_some] using times input legal
  · rintro raw ⟨input, parsed, legal⟩
    simpa only [parsed, Option.map_some, Option.getD_some] using spaces input legal

/-- Decoded correctness and the two exact caps observe the same fixed-width run. -/
theorem TimeSpaceBoundParsed.runs_correct {program : Complexity.Program α β}
    {parseInput : α → Option ι} {parseOutput : β → Option ο}
    {valid : ι → Prop} {post : ι → ο → Prop} {wordWidth : Nat}
    {timeBudget spaceBudget : ι → Nat}
    (bounds : program.TimeSpaceBoundParsed parseInput valid wordWidth timeBudget spaceBudget)
    (correct : program.CorrectParsed parseInput parseOutput valid post) :
    ∀ raw input, parseInput raw = some input → valid input →
      ∃ _ : width 0 raw ≤ wordWidth,
        ∃ depth, ∃ execution : program.Execution raw wordWidth depth,
          (∃ output answer, execution.Represents output ∧
            parseOutput output = some answer ∧ post input answer) ∧
          execution.result.steps ≤ timeBudget input ∧ execution.spaceWords ≤ spaceBudget input := by
  intro raw input parsed legal
  obtain ⟨admitted, depth, execution, timed, spaced⟩ := bounds raw ⟨input, parsed, legal⟩
  refine ⟨admitted, depth, execution, correct.post_of_execution parsed legal execution, ?_, ?_⟩
  · simpa only [parsed, Option.map_some, Option.getD_some] using timed
  · simpa only [parsed, Option.map_some, Option.getD_some] using spaced

end Complexity.Program
