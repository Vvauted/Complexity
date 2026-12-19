/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.AffineEnvelope
import Complexity.Computability.Ram.Compiler.Language.Program.ParsedMeasured

/-!
# Publishing a measured body under a fixed parser

`BodyBound` stores the depth, width policy, cost and precondition of the
actual source execution in the type of a reusable theorem. A client proves
that valid packets meet the precondition. The same proof then supplies
asymptotic and fixed-width guarantees without re-entering the source program.

The space estimate charges the input cursor plus the entire instruction
bound. Use `TimeSpaceOParsed.of_runs` for a tighter address bound.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler

universe u v z
variable {α : Type u} {β : Type v} {ι : Type z} [Input α] [Output β] [RamInput α]

/-- A measured return on each eligible raw input. This certificate makes no
claim about the decoded answer. It can be shared by clients with different
parsers, domains or budgets. -/
def BodyBound (program : Complexity.Program α β) (depth overhead : Nat)
    (cost : α → Nat) (eligible : α → Prop := fun _ => True) : Prop :=
  ∀ raw, eligible raw → ∀ w, width overhead raw ≤ w →
    ArenaMeasured program.source w (Ram.LanguageCompiler.ArrayFunction.heapLimit w) depth
      (program.source.body program.fn)
      (fun _ control _ steps => ∃ value, control = .returned value ∧ steps ≤ cost raw)
      ⟨program.args raw, Input.heap raw⟩ (RamInput.cursor raw)

variable {program : Complexity.Program α β} {depth overhead : Nat}
  {cost : α → Nat} {eligible : α → Prop}
  {parseInput : α → Option ι} {valid : ι → Prop}

/-- Fit both envelopes pointwise, using only legal packets. The execution is
still quantified over all word widths admitted by the declared time target. -/
theorem TimeSpaceOParsed.of_body {timeGrowth spaceGrowth : ι → Nat}
    (body : program.BodyBound depth overhead cost eligible)
    (allowed : ∀ raw input, parseInput raw = some input → valid input → eligible raw)
    (time : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      cost raw ≤ a * timeGrowth input + b)
    (space : ∃ a b : Nat, ∀ raw input, parseInput raw = some input → valid input →
      RamInput.cursor raw + cost raw ≤ a * spaceGrowth input + b) :
    program.TimeSpaceOParsed parseInput valid timeGrowth spaceGrowth := by
  obtain ⟨ta, tb, ht⟩ := time
  obtain ⟨sa, sb, hs⟩ := space
  refine TimeSpaceOParsed.of_measured depth overhead cost ta tb sa sb ?_ ht hs
  intro raw input parsed legal w admitted
  exact body raw (allowed raw input parsed legal) w ((width_le_timeWidth _ _ _).trans admitted)

/-- At a fixed width the input must fit and the literal budget must cover
all call overhead. No affine coefficients are introduced. -/
theorem TimeSpaceBoundParsed.of_body {w : Nat} {timeBudget spaceBudget : ι → Nat}
    (body : program.BodyBound depth overhead cost eligible)
    (capacity : FunctionCapacity program.source program.fn w depth
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w))
    (fits : ∀ raw input, parseInput raw = some input → valid input →
      eligible raw ∧ width overhead raw ≤ w ∧
      program.invocationBound (cost raw) ≤ timeBudget input ∧
      RamInput.cursor raw + program.invocationBound (cost raw) ≤ spaceBudget input) :
    program.TimeSpaceBoundParsed parseInput valid w timeBudget spaceBudget := by
  apply TimeSpaceBoundParsed.of_runs
  intro raw input parsed legal
  obtain ⟨allowed, admitted, timed, spaced⟩ := fits raw input parsed legal
  have run := RunsWithin.of_measured (program := program) (width_base admitted)
    capacity (body raw allowed w admitted)
  exact ⟨(width_mono_overhead (Nat.zero_le _) raw).trans admitted, run.mono timed spaced⟩

open Lean in
/-- Supply the eligibility proof to a parsed publication rule, then fit
the two remaining envelopes with the same preparation. -/
def Tactic.publishParsed (rule : Term) (allowed : Option Term)
    (prep : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) : MacroM (TSyntax `tactic) := do
  let proof := allowed.getD (← `(by intros; trivial))
  let fit ← match prep with
    | none => `(tactic| program_envelope)
    | some steps => `(tactic| program_envelope => $steps:tacticSeq)
  `(tactic| (refine $rule $proof ?_ ?_ <;> $fit:tactic))

/-- Apply a body certificate and fit both natural envelopes. Supply
`using allowed` to prove eligibility from parsing and validity. Otherwise
`intros; trivial` must prove it. The optional `=>` block prepares each comparison. -/
syntax "program_resources " term:max (" using " term:max)? (" => " tacticSeq)? : tactic

macro_rules
  | `(tactic| program_resources $body:term $[using $allowed:term]? $[=> $prep:tacticSeq]?) => do
    Tactic.publishParsed (← `(Complexity.Program.TimeSpaceOParsed.of_body $body)) allowed prep

end Complexity.Program
