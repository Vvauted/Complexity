/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ParsedMeasured
import Complexity.Computability.Ram.Compiler.Language.Arena.Space
import Complexity.Analysis.AffineEnvelope

/-!
# Time and physical space from one small-arena measurement

The heap budget includes the preloaded input and all temporary allocations.
The machine keeps its original stack base. A fixed call depth contributes a
fixed number of stack words regardless of how many times a loop runs.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler

universe u v z
variable {α : Type u} {β : Type v} {ι : Type z} [Input α] [Output β] [RamInput α]
variable {program : Complexity.Program α β}

/-- Words reserved by all active frames, including the entry frame. -/
def frameBudget (program : Complexity.Program α β) (depth : Nat) : Nat :=
  (depth + 1) * Ram.ABI.frameSize (programControl program.source)

/-- The input and every measured action fit the specified heap prefix.
`heapWords` is an absolute prefix length, including the initial reservation.
The actual machine separator must still be large enough. -/
structure MeasuredFootprint (program : Complexity.Program α β)
    (raw : α) (w depth cost heapWords : Nat) : Prop where
  separated : heapWords ≤ Ram.LanguageCompiler.ArrayFunction.heapLimit w
  input : ArenaRep (RamInput.placement raw w) (RamInput.cursor raw) heapWords
    (Input.heap raw) (RamInput.entry raw w)
  body : ArenaMeasured program.source w heapWords depth (program.source.body program.fn)
    (fun _ control _ steps => ∃ value, control = .returned value ∧ steps ≤ cost)
    ⟨program.args raw, Input.heap raw⟩ (RamInput.cursor raw)

/-- Use the count and address bound of a single lowered execution. No
relation between the proposed time and space bounds is required. -/
theorem MeasuredFootprint.runsWithin {raw : α} {w depth cost heapWords : Nat}
    (measured : program.MeasuredFootprint raw w depth cost heapWords)
    (admitted : 1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth (RamInput.words raw) ≤ w)
    (capacity : FunctionCapacity program.source program.fn w depth
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w)) :
    program.RunsWithin raw w (program.invocationBound cost)
      (heapWords + program.frameBudget depth) := by
  obtain ⟨finish, value, finalCursor, steps, execution, ready, counted, bounded⟩ :=
    ArenaMeasured.exists_returned_iff.mp measured.body
  obtain ⟨outcome, _, _, _, bodyEq, physical⟩ := counted.execute_space
    (program.launch admitted capacity) measured.separated measured.input
  refine ⟨depth, outcome, ?_, physical⟩
  rw [outcome.steps_eq, bodyEq]
  exact Nat.add_le_add_right
    (Ram.LocalCompiler.Function.callSteps_mono _ _ (Nat.add_le_add_right bounded 2)) 1

/-- Time and space budgets indexed by the raw input at every admitted
width. A domain predicate can express prerequisites proved by the parser. -/
def FootprintBound (program : Complexity.Program α β) (depth overhead : Nat)
    (cost heapWords : α → Nat) (eligible : α → Prop := fun _ => True) : Prop :=
  ∀ raw, eligible raw → ∀ w, width overhead raw ≤ w →
    program.MeasuredFootprint raw w depth (cost raw) (heapWords raw)

variable {depth overhead : Nat} {cost heapWords : α → Nat} {eligible : α → Prop}
  {parseInput : α → Option ι} {valid : ι → Prop}

/-- Fit independent pointwise time and space envelopes after parsing.
The intercepts absorb the entry cost and fixed stack reservation. -/
theorem TimeSpaceOParsed.of_footprint {timeGrowth spaceGrowth : ι → Nat}
    (body : program.FootprintBound depth overhead cost heapWords eligible)
    (allowed : ∀ raw input, parseInput raw = some input → valid input → eligible raw)
    (time : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      cost raw ≤ a * timeGrowth input + b)
    (space : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      heapWords raw ≤ a * spaceGrowth input + b) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth := by
  obtain ⟨ta, tb, ht⟩ := time
  obtain ⟨sa, sb, hs⟩ := space
  let scale := max overhead (program.capacityOverhead depth)
  apply TimeSpaceOParsed.of_affine scale ta (tb + program.invocationBound 0)
    sa (sb + program.frameBudget depth)
  intro raw input parsed legal w admitted
  have base := (width_le_timeWidth scale raw (timeGrowth input)).trans admitted
  have smaller := (width_mono_overhead (Nat.le_max_left _ _) raw).trans base
  have capacity := program.capacity_of_le depth (Nat.le_max_right _ _) base
  have m := body raw (allowed raw input parsed legal) w smaller
  apply (m.runsWithin (timeWidth_base admitted) capacity).mono
  · rw [invocationBound_eq, ← Nat.add_assoc]
    exact Nat.add_le_add_right (ht raw input parsed legal) _
  · rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (hs raw input parsed legal) _

/-- A fixed-width client proves the exact invocation and frame charges
fit its numerical budgets. It cannot choose affine coefficients. -/
theorem TimeSpaceBoundParsed.of_footprint {w : Nat} {timeBudget spaceBudget : ι → Nat}
    (body : program.FootprintBound depth overhead cost heapWords eligible)
    (capacity : FunctionCapacity program.source program.fn w depth
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w))
    (fits : ∀ raw input, parseInput raw = some input → valid input →
      eligible raw ∧ width overhead raw ≤ w ∧
      program.invocationBound (cost raw) ≤ timeBudget input ∧
      heapWords raw + program.frameBudget depth ≤ spaceBudget input) :
    program.TimeSpaceBoundParsed parseInput valid w timeBudget spaceBudget := by
  apply TimeSpaceBoundParsed.of_runs
  intro raw input parsed legal
  obtain ⟨allowed, admitted, timed, spaced⟩ := fits raw input parsed legal
  have run := (body raw allowed w admitted).runsWithin (width_base admitted) capacity
  exact ⟨(width_mono_overhead (Nat.zero_le _) raw).trans admitted, run.mono timed spaced⟩

/-- Publish both affine envelopes of a small-arena body. For nontrivial
eligibility apply `TimeSpaceOParsed.of_footprint` directly. -/
syntax "program_footprint " term:max (" => " tacticSeq)? : tactic

macro_rules
  | `(tactic| program_footprint $body:term) =>
    `(tactic| (refine Complexity.Program.TimeSpaceOParsed.of_footprint $body
                 (by intros; trivial) ?_ ?_ <;> program_envelope))
  | `(tactic| program_footprint $body:term => $prep:tacticSeq) =>
    `(tactic| (refine Complexity.Program.TimeSpaceOParsed.of_footprint $body
                 (by intros; trivial) ?_ ?_ <;> program_envelope => $prep:tacticSeq))

end Complexity.Program
