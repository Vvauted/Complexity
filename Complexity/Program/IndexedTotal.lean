/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Basic

/-!
# Publishing input-indexed source contracts

A source contract can be indexed by a mathematical observation of the
input, even when the source arguments contain only a handle to that data.
-/

namespace Complexity.Program

universe u v

variable {α : Type u} {β : Type v} [Input α] [Output β]

/-- Select the source contract at each legal mathematical input. Establish its
precondition from the fixed input representation and legality, then interpret
its result at the actual final heap. No machine budget is required. -/
theorem Correct.of_functionTotalAt {p : Program α β} {valid : α → Prop} {post : α → β → Prop}
    {pre : α → Language.Env p.signatures[p.fn].params → Language.Heap → Prop}
    {result : α → Language.Env p.signatures[p.fn].params → Language.Heap →
      Language.Value p.signatures[p.fn].result → Language.Heap → Prop}
    (specification : ∀ x, Language.FunctionTotal p.source p.fn (pre x) (result x))
    (input : ∀ x, valid x → p.inputRepresentation.Rel x (p.args x) (Input.heap x) →
      pre x (p.args x) (Input.heap x))
    (output : ∀ x, valid x → ∀ value heap,
      result x (p.args x) (Input.heap x) value heap →
        ∃ y, p.resultRepresentation.Rel y value heap ∧ post x y) : p.Correct valid post := by
  intro x legal
  exact Correct.of_functionTotal (p := p) (valid := (· = x)) (post := post)
    (specification x) (by rintro _ rfl; exact input _ legal (p.input_represented _))
    (by rintro _ rfl; exact output _ legal) x rfl

end Complexity.Program
