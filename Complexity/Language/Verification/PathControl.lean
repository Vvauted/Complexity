/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.PathEvidence

/-!
# Loop and scope observations on a successful path

A loop exposes its actual exit and the call hypotheses at reached iterations.
A scope passes the current contents of the retained objects to its continuation
after checking roots in the full final state of the body.
-/

namespace Complexity.Language

/-- Separate the safety check before release from the postcondition after release. -/
def ScopeExit (safe next : Prop) : Prop := safe ∧ next

theorem ScopeExit.safe {safe next : Prop} (exit : ScopeExit safe next) : safe := exit.1

theorem ScopeExit.next {safe next : Prop} (exit : ScopeExit safe next) : next := exit.2

namespace PathEvidence

variable {signatures : List Signature} {pg : Program signatures}
    {P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {Γ : List Ty} {result : Ty} {normal : State Γ → Prop}
    {returned : Value result → State Γ → Prop} {entry : State Γ}
    {body : Stmt signatures Γ result}

/-- Only a normal loop exit reaches the normal continuation. -/
theorem loop {guard : Stmt signatures Γ .bool}
    (path : PathEvidence pg P (.while guard body) normal returned entry) :
    (∃ finish, Exec pg (.while guard body) entry finish .normal ∧
      Along pg P (.while guard body) entry ∧ normal finish) ∨
    (∃ value finish, Exec pg (.while guard body) entry finish (.returned value) ∧
      Along pg P (.while guard body) entry ∧ returned value finish) := by
  obtain ⟨⟨finish, control, run, post⟩, along⟩ := path
  cases control with
  | normal => exact Or.inl ⟨finish, run, along, post⟩
  | returned value => exact Or.inr ⟨value, finish, run, along, post⟩
  | fault _ => exact False.elim post

/-- Both ways out of a successful scope retain the body's root check. -/
theorem scope (path : PathEvidence pg P (.scope body) normal returned entry) :
    PathEvidence pg P body
      (fun finish => ScopeExit (ScopeSafe entry.heap finish (.normal : Control result))
        (normal ⟨finish.locals, finish.heap.take entry.heap.objects.size⟩))
      (fun value finish => ScopeExit (ScopeSafe entry.heap finish (.returned value))
        (returned value ⟨finish.locals, finish.heap.take entry.heap.objects.size⟩))
      entry :=
  ⟨(TotalWP.scope_iff body).mp path.1, path.2⟩

end PathEvidence
end Complexity.Language
