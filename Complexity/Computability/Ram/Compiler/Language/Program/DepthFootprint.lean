/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.Capacity.Polynomial
import Complexity.Computability.Ram.Compiler.Language.Program.FrameBounds
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedInput

/-!
# Publishing joint resource bounds with input-dependent nesting

Measure one actual execution inside a small arena at every admitted width.
Prove a polynomial envelope on the live frames to fit the fixed machine
address policy. Separately bound the sum of the reserved heap and all
active frames in terms of the desired space growth. The instruction
envelope may use a different size parameter.
-/

namespace Complexity.Program

open Ram.LanguageCompiler

universe u v z
variable {α : Type u} {β : Type v} {ι : Type z} [Input α] [Output β] [RamInput α]
    {program : Complexity.Program α β}

/-- A measured footprint at a depth determined by the raw input. -/
def DepthFootprintBound (program : Complexity.Program α β) (overhead : Nat)
    (depth cost heapWords : α → Nat) (eligible : α → Prop := fun _ => True) : Prop :=
  ∀ raw, eligible raw → ∀ w, width overhead raw ≤ w →
    program.MeasuredFootprint raw w (depth raw) (cost raw) (heapWords raw)

variable {depth cost heapWords : α → Nat} {eligible : α → Prop} {overhead : Nat}
    {parseInput : α → Option ι} {valid : ι → Prop}

/-- A fixed width surcharge suffices for this many active frames.
The growth envelope uses the registered input words, independent of
the later choice of time or space comparison. -/
def FramesFit (depth : α → Nat) (eligible : α → Prop) : Prop :=
  ∃ coefficient degree : Nat, ∀ raw, eligible raw →
    depth raw + 1 ≤ coefficient *
      ((RamInput.words raw).size + ArrayFunction.inputMax (RamInput.words raw) + 2) ^ degree

/-- A linear envelope on the number of registered input words is
enough for capacity. No frame or code-size constants appear in the
author's proof. -/
theorem FramesFit.of_words {a b : Nat}
    (bounded : ∀ raw, eligible raw → depth raw ≤ a * (RamInput.words raw).size + b) :
    FramesFit depth eligible :=
  ⟨a + b + 1, 1, fun raw ok => depth_succ_le_pow_of_affine (bounded raw ok)⟩

/-- A returning body checked under the input reservation uses no
additional heap prefix. Even empty objects must have a legal base.
Checking only the final cursor would miss temporary allocations. -/
theorem DepthFootprintBound.of_reserved
    (empty : ∀ raw, eligible raw → ∀ w, width overhead raw ≤ w →
      ∀ {id obj}, (Input.heap raw).objects[id]? = some obj →
        (heapObjectWords (RamInput.placement raw w) obj).size = 0 →
        (RamInput.placement raw w id).toNat ≤ RamInput.cursor raw)
    (body : ∀ raw, eligible raw → ∀ w, width overhead raw ≤ w →
      ArenaReturns program.source w (RamInput.cursor raw) (depth raw)
        (program.source.body program.fn) ⟨program.args raw, Input.heap raw⟩
        (RamInput.cursor raw) (RamInput.cursor raw) (cost raw)) :
    program.DepthFootprintBound overhead depth cost RamInput.cursor eligible := by
  intro raw ok w admitted
  have initial := RamInput.arena raw w (width_base admitted)
  exact MeasuredFootprint.of_returns initial.cursor_le
    (initial.at_cursor (empty raw ok w admitted)) (body raw ok w admitted)

/-- Transfer the instruction and physical-address bounds of one
measurement to the two parsed comparisons. -/
theorem TimeSpaceOParsed.of_depth_footprint {timeGrowth spaceGrowth : ι → Nat}
    (body : program.DepthFootprintBound overhead depth cost heapWords eligible)
    (capacity : FramesFit depth eligible)
    (allowed : ∀ raw input, parseInput raw = some input → valid input → eligible raw)
    (time : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      cost raw ≤ a * timeGrowth input + b)
    (space : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      heapWords raw + program.frameBudget (depth raw) ≤ a * spaceGrowth input + b) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth := by
  obtain ⟨ta, tb, ht⟩ := time
  obtain ⟨sa, sb, hs⟩ := space
  obtain ⟨coefficient, degree, fits⟩ := capacity
  let scale := max overhead (program.capacityOverheadPow coefficient degree)
  apply TimeSpaceOParsed.of_affine scale ta (tb + program.invocationBound 0) sa sb
  intro raw input parsed legal w admitted
  have ok := allowed raw input parsed legal
  have base := (width_le_timeWidth scale raw (timeGrowth input)).trans admitted
  have smaller := (width_mono_overhead (Nat.le_max_left _ _) raw).trans base
  have room := program.capacity_of_depth_le_pow (fits raw ok) (Nat.le_max_right _ _) base
  have measured := body raw ok w smaller
  apply (measured.runsWithin (timeWidth_base admitted) room).mono
  · rw [invocationBound_eq, ← Nat.add_assoc]
    exact Nat.add_le_add_right (ht raw input parsed legal) _
  · exact hs raw input parsed legal

/-- Independently compare heap words and nesting with the requested
space scale. The frame size and entry reservation are supplied here. -/
theorem TimeSpaceOParsed.of_depth_bounds {timeGrowth spaceGrowth : ι → Nat}
    (body : program.DepthFootprintBound overhead depth cost heapWords eligible)
    (capacity : FramesFit depth eligible)
    (allowed : ∀ raw input, parseInput raw = some input → valid input → eligible raw)
    (time : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      cost raw ≤ a * timeGrowth input + b)
    (heap : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      heapWords raw ≤ a * spaceGrowth input + b)
    (frames : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      depth raw ≤ a * spaceGrowth input + b) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth := by
  obtain ⟨ha, hb, hs⟩ := heap
  obtain ⟨a, b, hd⟩ := frames
  refine TimeSpaceOParsed.of_depth_footprint body capacity allowed time
    ⟨ha + a * Ram.ABI.frameSize (programControl program.source), hb + program.frameBudget b, ?_⟩
  intro raw input parsed ok
  exact program.heap_add_frameBudget_affine
    (hs raw input parsed ok) (hd raw input parsed ok)

/-- With identity parsing, a space scale bounded by the number of raw
words lets the same depth comparison prove capacity. This common case
requires no choice of polynomial coefficients from the caller. -/
theorem TimeSpaceOParsed.of_input_space {timeGrowth spaceGrowth : α → Nat}
    (body : program.DepthFootprintBound overhead depth cost heapWords eligible)
    (size : ∀ raw, eligible raw → spaceGrowth raw ≤ (RamInput.words raw).size)
    (time : ∃ a b : Nat, ∀ raw, eligible raw → cost raw ≤ a * timeGrowth raw + b)
    (heap : ∃ a b : Nat, ∀ raw, eligible raw → heapWords raw ≤ a * spaceGrowth raw + b)
    (frames : ∃ a b : Nat, ∀ raw, eligible raw → depth raw ≤ a * spaceGrowth raw + b) :
    program.TimeSpaceOParsed some eligible timeGrowth spaceGrowth := by
  obtain ⟨a, b, depthLe⟩ := frames
  have capacity : FramesFit depth eligible := by
    apply FramesFit.of_words (a := a) (b := b)
    intro raw ok
    exact (depthLe raw ok).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left a (size raw ok)) b)
  apply TimeSpaceOParsed.of_depth_bounds body capacity
  · rintro _ _ ⟨⟩ ok
    exact ok
  · obtain ⟨ta, tb, bound⟩ := time
    refine ⟨ta, tb, ?_⟩
    rintro _ _ ⟨⟩ ok
    exact bound _ ok
  · obtain ⟨ha, hb, bound⟩ := heap
    refine ⟨ha, hb, ?_⟩
    rintro _ _ ⟨⟩ ok
    exact bound _ ok
  · refine ⟨a, b, ?_⟩
    rintro _ _ ⟨⟩ ok
    exact depthLe _ ok

/-- A numerical budget must cover the body and stack at each actual depth.
Capacity is required only for the parser's accepted inputs, which can
form a strict subset of the body theorem's domain. -/
theorem TimeSpaceBoundParsed.of_depth_footprint {w : Nat} {timeBudget spaceBudget : ι → Nat}
    (body : program.DepthFootprintBound overhead depth cost heapWords eligible)
    (fits : ∀ raw input, parseInput raw = some input → valid input →
      eligible raw ∧ width overhead raw ≤ w ∧
      FunctionCapacity program.source program.fn w (depth raw)
        (Ram.LanguageCompiler.ArrayFunction.heapLimit w) ∧
      program.invocationBound (cost raw) ≤ timeBudget input ∧
      heapWords raw + program.frameBudget (depth raw) ≤ spaceBudget input) :
    program.TimeSpaceBoundParsed parseInput valid w timeBudget spaceBudget := by
  apply TimeSpaceBoundParsed.of_runs
  intro raw input parsed legal
  obtain ⟨ok, admitted, capacity, timed, spaced⟩ := fits raw input parsed legal
  have run := (body raw ok w admitted).runsWithin (width_base admitted) capacity
  exact ⟨(width_mono_overhead (Nat.zero_le _) raw).trans admitted, run.mono timed spaced⟩

end Complexity.Program
