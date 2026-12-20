/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Basic
import Complexity.Language.Verification

/-!
# Observations from one successful source invocation

Start with the body of a successful evaluation. A reached call exposes
its result and the heap passed to the continuation. A branch exposes
the guard value together with the selected statement.
-/

namespace Complexity.Language.TotalWP

variable {signatures : List Signature} {program : Program signatures}
variable {fn : Fin signatures.length}

/-- Recover the body predicate at the given arguments and starting heap. -/
theorem of_eval_at {args : Env signatures[fn].params} {heap : Heap}
    {v : Value signatures[fn].result} {f : Heap}
    (h : program.eval fn args heap = Part.some (.ok v, f)) :
    TotalWP program (program.body fn) (fun _ => False)
      (fun value finish => value = v ∧ finish.heap = f) ⟨args, heap⟩ := by
  obtain ⟨finish, execution, finalHeap⟩ := Program.eval_eq_ok_iff.mp h
  exact ⟨finish, .returned v, execution, rfl, finalHeap⟩

variable {Γ : List Ty} {result : Ty} {normal : State Γ → Prop}
variable {returned : Value result → State Γ → Prop} {entry : State Γ}

/-- The continuation starts with the caller's locals and the callee's final heap. -/
theorem call_success {args : Args Γ signatures[fn].params}
    {continuation : Stmt signatures (signatures[fn].result :: Γ) result}
    (h : TotalWP program (.call fn args continuation) normal returned entry) :
    ∃ value heap, program.eval fn (args.eval entry.locals) entry.heap = Part.some (.ok value, heap) ∧
      TotalWP program continuation (fun finish => normal finish.tail)
        (fun result finish => returned result finish.tail)
        (State.cons value ⟨entry.locals, heap⟩) := by
  obtain ⟨_, control, execution, post⟩ := h
  cases execution with
  | callReturn callee body =>
    exact ⟨_, _, Program.eval_eq_ok_iff.mpr ⟨_, callee, rfl⟩, _, control, body, post⟩
  | callFault | callMissingReturn => exact False.elim post

/-- Retain the decision at the current locals along with its branch proof. -/
theorem branch_outcome {condition : Atom Γ .bool} {yes no : Stmt signatures Γ result}
    (h : TotalWP program (.ite condition yes no) normal returned entry) :
    (condition.eval entry.locals = true ∧ TotalWP program yes normal returned entry) ∨
    (condition.eval entry.locals = false ∧ TotalWP program no normal returned entry) := by
  have selected := (ite_iff condition yes no).mp h
  split at selected
  · exact Or.inl ⟨by assumption, selected⟩
  · exact Or.inr ⟨Bool.eq_false_iff.mpr (by assumption), selected⟩

variable {condition : Atom Γ .bool} {yes no : Stmt signatures Γ result}

/-- Recover the first branch when the current test is known to be true. -/
theorem branch_on_true (h : TotalWP program (.ite condition yes no) normal returned entry)
    (chosen : condition.eval entry.locals = true) : TotalWP program yes normal returned entry := by
  rw [ite_iff, chosen] at h
  exact h

/-- Recover the second branch when the current test is known to be false. -/
theorem branch_on_false (h : TotalWP program (.ite condition yes no) normal returned entry)
    (chosen : condition.eval entry.locals = false) : TotalWP program no normal returned entry := by
  rw [ite_iff, chosen] at h
  exact h

end Complexity.Language.TotalWP
