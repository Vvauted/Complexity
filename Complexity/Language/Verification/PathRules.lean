/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification

/-!
# Following a known source path

These rules select a proved branch and propagate the two postconditions
through a sequence. They complement the existing directional rules for
primitive bindings, assignments and successful typed accesses.
-/

namespace Complexity.Language.TotalWP

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}
    {program : Program signatures} {normal : State Γ → Prop}
    {returned : Value result → State Γ → Prop} {entry : State Γ}
    {condition : Atom Γ .bool} {yes no : Stmt signatures Γ result}

/-- Follow the first branch when the current test evaluates to true. -/
theorem ite_true (test : condition.eval entry.locals = true)
    (body : TotalWP program yes normal returned entry) :
    TotalWP program (.ite condition yes no) normal returned entry := by
  rw [ite_iff, if_pos test]
  exact body

/-- Follow the second branch when the current test evaluates to false. -/
theorem ite_false (test : condition.eval entry.locals = false)
    (body : TotalWP program no normal returned entry) :
    TotalWP program (.ite condition yes no) normal returned entry := by
  rw [ite_iff, test]
  exact body

/-- Only normal completion enters the second statement. A return from the
first statement satisfies the enclosing return postcondition directly. -/
theorem seq_step {first second : Stmt signatures Γ result}
    (head : TotalWP program first (TotalWP program second normal returned) returned entry) :
    TotalWP program (.seq first second) normal returned entry :=
  (seq_iff first second).mpr head

/-- A return delivers the evaluated value and the current state. -/
theorem ret {value : Atom Γ result} (post : returned (value.eval entry.locals) entry) :
    TotalWP program (.ret value) normal returned entry :=
  (ret_iff value).mpr post

/-- Skip preserves the current state and continues normally. -/
theorem skip (post : normal entry) : TotalWP program .skip normal returned entry :=
  skip_iff.mpr post

end Complexity.Language.TotalWP
