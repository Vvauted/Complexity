/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Parsed

/-!
# Reusing raw correctness through fixed parsers

`CorrectParsed.of_correct` takes an existing raw contract. The input proof
justifies its precondition and the output proof decodes the value satisfying
its postcondition. Both proofs can use the same parse equation and legality
hypothesis. Use `CorrectParsed.of_correct_some` for unchanged outputs and
`correctParsed_some_some` when both interfaces are unchanged.
-/

namespace Complexity.Program

universe u v w z
variable {α : Type u} {β : Type v} {ι : Type w} {ο : Type z}
variable [Input α] [Output β] {program : Complexity.Program α β}
variable {pre : α → Prop} {rawPost : α → β → Prop}
variable {parseInput : α → Option ι} {valid : ι → Prop}

/-- Apply a raw contract to every accepted legal input. The output parser
must succeed on the actual return and establish the mathematical postcondition. -/
theorem CorrectParsed.of_correct {parseOutput : β → Option ο} {post : ι → ο → Prop}
    (correct : program.Correct pre rawPost)
    (inputs : ∀ raw input, parseInput raw = some input → valid input → pre raw)
    (outputs : ∀ raw input, parseInput raw = some input → valid input →
      ∀ output, rawPost raw output →
        ∃ answer, parseOutput output = some answer ∧ post input answer) :
    program.CorrectParsed parseInput parseOutput valid post := by
  intro raw input parsed legal
  obtain ⟨output, returned, property⟩ := correct raw (inputs raw input parsed legal)
  obtain ⟨answer, decoded, result⟩ := outputs raw input parsed legal output property
  exact ⟨output, answer, returned, decoded, result⟩

/-- When the raw output is already the answer, it suffices to relate the raw
postcondition to the specification at the parsed input. -/
theorem CorrectParsed.of_correct_some {post : ι → β → Prop}
    (correct : program.Correct pre rawPost)
    (inputs : ∀ raw input, parseInput raw = some input → valid input → pre raw)
    (outputs : ∀ raw input, parseInput raw = some input → valid input →
      ∀ output, rawPost raw output → post input output) :
    program.CorrectParsed parseInput some valid post :=
  CorrectParsed.of_correct correct inputs fun raw input parsed legal output property =>
    ⟨output, rfl, outputs raw input parsed legal output property⟩

/-- Rewrite identity parsers away to expose the ordinary `Program.Correct`
goal expected by `program_correct`. -/
@[simp] theorem correctParsed_some_some {valid : α → Prop} {post : α → β → Prop} :
    program.CorrectParsed some some valid post ↔ program.Correct valid post := by
  simp [CorrectParsed, Correct]

end Complexity.Program
