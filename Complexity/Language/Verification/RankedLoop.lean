/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Locals.While.Represented

/-!
# Data-dependent progress of a source loop

A round starts at a represented mathematical index. Its guard may change
the heap. A true decision establishes `active` on that actual state and
a false one establishes `normal`. The body can return directly. Only
a normal continuation needs a smaller index. The natural rank bounds
continuations, so an immediate return at rank zero is permitted.
-/

namespace Complexity.Language

universe u

/-- A source invariant and the two total-correctness obligations for
one round. No machine or cost parameters occur in the certificate. -/
structure RankedLoop {signatures : List Signature} {Γ : List Ty} {result : Ty}
    (program : Program signatures) (guard : Stmt signatures Γ .bool)
    (body : Stmt signatures Γ result) (Index : Type u) where
  /-- The current observation, including all mathematical invariants. -/
  invariant : Index → State Γ → Prop
  /-- What is known on the actual state after a successful true guard. -/
  active : Index → State Γ → Prop
  /-- Strictly decreases on every continuing path. -/
  rank : Index → Nat
  /-- Postcondition when the loop falls through. -/
  normal : State Γ → Prop
  /-- Postcondition when the body returns. -/
  returned : Value result → State Γ → Prop
  /-- A guard must produce a Boolean result. -/
  test : ∀ i s, invariant i s → TotalWP program guard (fun _ => False)
    (fun again after => if again then active i after else normal after) s
  /-- A body must return or exhibit a strictly smaller represented index. -/
  advance : ∀ i s, active i s → TotalWP program body
    (fun after => ∃ j, invariant j after ∧ rank j < rank i) returned s

/-- The same progress witness establishes total correctness before
any instruction bounds, capacity or word-width checks are supplied. -/
theorem RankedLoop.total {signatures : List Signature} {Γ : List Ty} {result : Ty}
    {program : Program signatures} {guard : Stmt signatures Γ .bool}
    {body : Stmt signatures Γ result} {Index : Type u}
    (proof : RankedLoop program guard body Index) {i : Index} {entry : State Γ}
    (initial : proof.invariant i entry) :
    TotalWP program (.while guard body) proof.normal proof.returned entry := by
  refine TotalWP.while_rel proof.invariant (fun _ => True) (measure proof.rank).wf
    ?_ trivial initial
  intro index start _ related
  refine (proof.test index start related).mono_post (fun _ h => h) ?_
  intro again after condition
  cases again with
  | false => exact condition
  | true =>
    refine (proof.advance index after condition).mono_post ?_ (fun _ _ h => h)
    rintro _ ⟨j, preserved, decrease⟩
    exact ⟨j, trivial, preserved, decrease⟩

end Complexity.Language
