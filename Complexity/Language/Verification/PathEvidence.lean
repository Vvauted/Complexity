/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.CallInduction
import Complexity.Language.Verification.Invocation

/-!
# Observations and call hypotheses on a successful path

Pair total correctness with the call hypotheses available at the same
statement entry. Each elimination rule retains only the evidence for the
reached continuation, including the actual heap after a write or call.
-/

namespace Complexity.Language

variable {signatures : List Signature}

/-- Total source correctness and the call hypotheses along this invocation. -/
def PathEvidence (pg : Program signatures)
    (P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    {Γ : List Ty} {result : Ty} (stmt : Stmt signatures Γ result)
    (normal : State Γ → Prop) (returned : Value result → State Γ → Prop)
    (entry : State Γ) : Prop :=
  TotalWP pg stmt normal returned entry ∧ Along pg P stmt entry

namespace PathEvidence

variable {pg : Program signatures}
    {P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {fn : Fin signatures.length}

/-- Start at the body of a successful invocation with its exact result and heap. -/
theorem of_eval_at {args : Env signatures[fn].params} {heap : Heap}
    {v : Value signatures[fn].result} {f : Heap}
    (h : pg.eval fn args heap = Part.some (.ok v, f))
    (along : Along pg P (pg.body fn) ⟨args, heap⟩) :
    PathEvidence pg P (pg.body fn) (fun _ => False)
      (fun value finish => value = v ∧ finish.heap = f) ⟨args, heap⟩ :=
  ⟨TotalWP.of_eval_at h, along⟩

variable {Γ : List Ty} {result : Ty} {normal : State Γ → Prop}
    {returned : Value result → State Γ → Prop} {entry : State Γ}

/-- Bind the primitive value for the duration of its continuation. -/
theorem letPrim {τ : Ty} {value : Prim Γ τ} {continuation : Stmt signatures (τ :: Γ) result}
    (h : PathEvidence pg P (.letPrim value continuation) normal returned entry) :
    PathEvidence pg P continuation (fun finish => normal finish.tail)
      (fun result finish => returned result finish.tail)
      (State.cons (value.eval entry.locals) entry) :=
  ⟨(TotalWP.letPrim_iff value continuation).mp h.1, h.2⟩

/-- Only a normal execution of the first statement reaches the second. -/
theorem seq {first second : Stmt signatures Γ result}
    (h : PathEvidence pg P (.seq first second) normal returned entry) :
    PathEvidence pg P first (fun mid => PathEvidence pg P second normal returned mid)
      returned entry := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  obtain ⟨mid, control, run, post⟩ := (TotalWP.seq_iff first second).mp wp
  refine ⟨⟨mid, control, run, ?_⟩, along.1⟩
  cases control with
  | normal => exact ⟨post, along.2 mid run⟩
  | returned _ | fault _ => exact post

/-- Returning discharges the return postcondition directly. -/
theorem ret {value : Atom Γ result}
    (h : PathEvidence pg P (.ret value) normal returned entry) :
    returned (value.eval entry.locals) entry :=
  (TotalWP.ret_iff value).mp h.1

/-- A skip leaves the entry unchanged. -/
theorem skip (h : PathEvidence pg P .skip normal returned entry) : normal entry :=
  TotalWP.skip_iff.mp h.1

/-- An assignment updates the selected caller local. -/
theorem assign {τ : Ty} {target : Var Γ τ} {value : Prim Γ τ}
    (h : PathEvidence pg P (.assign target value) normal returned entry) :
    normal (entry.set target (value.eval entry.locals)) :=
  (TotalWP.assign_iff target value).mp h.1

/-- A successful write supplies the next heap and its normal postcondition. -/
theorem write {kind : CellTy} {buffer : Atom Γ (.buffer kind)}
    {index : Atom Γ .nat} {value : Atom Γ kind.toTy}
    (h : PathEvidence pg P (.write buffer index value) normal returned entry) :
    ∃ heap, entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
      (kind.ofValue (value.eval entry.locals)) = .ok heap ∧ normal ⟨entry.locals, heap⟩ :=
  (TotalWP.write_iff buffer index value).mp h.1

/-- Use the successful read to select the continuation at the observed value. -/
theorem read {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}
    {continuation : Stmt signatures (kind.toTy :: Γ) result}
    (h : PathEvidence pg P (.read buffer index continuation) normal returned entry) :
    ∃ value, entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value ∧
      PathEvidence pg P continuation (fun finish => normal finish.tail)
        (fun result finish => returned result finish.tail)
        (State.cons (kind.toValue value) entry) := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  obtain ⟨value, loaded, next⟩ := (TotalWP.read_iff buffer index continuation).mp wp
  exact ⟨value, loaded, next, along value loaded⟩

/-- The child hypothesis and continuation use the same successful call. -/
theorem call {args : Args Γ signatures[fn].params}
    {continuation : Stmt signatures (signatures[fn].result :: Γ) result}
    (h : PathEvidence pg P (.call fn args continuation) normal returned entry) :
    ∃ value heap, pg.eval fn (args.eval entry.locals) entry.heap = Part.some (.ok value, heap) ∧
      P fn (args.eval entry.locals) entry.heap value heap ∧
      PathEvidence pg P continuation (fun finish => normal finish.tail)
        (fun result finish => returned result finish.tail)
        (State.cons value ⟨entry.locals, heap⟩) := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  obtain ⟨value, heap, success, next⟩ := TotalWP.call_success wp
  obtain ⟨child, rest⟩ := along value heap success
  exact ⟨value, heap, success, child, next, rest⟩

/-- Each alternative records the decision at the same entry as its body. -/
theorem branch {condition : Atom Γ .bool} {yes no : Stmt signatures Γ result}
    (h : PathEvidence pg P (.ite condition yes no) normal returned entry) :
    (condition.eval entry.locals = true ∧ PathEvidence pg P yes normal returned entry) ∨
    (condition.eval entry.locals = false ∧ PathEvidence pg P no normal returned entry) := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  rcases TotalWP.branch_outcome wp with ⟨test, selected⟩ | ⟨test, selected⟩
  · exact Or.inl ⟨test, selected, along.1 test⟩
  · exact Or.inr ⟨test, selected, along.2 test⟩

end PathEvidence
end Complexity.Language
