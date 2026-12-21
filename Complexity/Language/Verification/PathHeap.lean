/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.PathEvidence

/-!
# Heap and option observations on a successful path

Each rule pairs the observed operation with the call hypotheses for the
continuation at precisely those coordinates. Only allocation changes the
heap on entry to the continuation.
-/

namespace Complexity.Language.PathEvidence

variable {signatures : List Signature} {pg : Program signatures}
    {P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {Γ : List Ty} {result : Ty} {normal : State Γ → Prop}
    {returned : Value result → State Γ → Prop} {entry : State Γ}
    {kind : CellTy}

/-- Bind the buffer and heap returned together by the allocation. -/
theorem alloc {length : Atom Γ .nat} {initial : Atom Γ kind.toTy}
    {continuation : Stmt signatures (.buffer kind :: Γ) result}
    (h : PathEvidence pg P (.alloc length initial continuation) normal returned entry) :
    ∃ ref heap, entry.heap.alloc (length.eval entry.locals)
      (kind.ofValue (initial.eval entry.locals)) = (ref, heap) ∧
      PathEvidence pg P continuation (fun finish => normal finish.tail)
        (fun value finish => returned value finish.tail)
        (State.cons ref ⟨entry.locals, heap⟩) := by
  let allocated := entry.heap.alloc (length.eval entry.locals)
    (kind.ofValue (initial.eval entry.locals))
  exact ⟨allocated.1, allocated.2, rfl, (TotalWP.alloc_iff length initial continuation).mp h.1, h.2⟩

/-- Bind the new node reference in the heap that stores the supplied head and tail. -/
theorem consNode {head : Atom Γ kind.toTy} {tail : Atom Γ (.option (.node kind))}
    {continuation : Stmt signatures (.node kind :: Γ) result}
    (h : PathEvidence pg P (.consNode head tail continuation) normal returned entry) :
    ∃ ref heap, entry.heap.cons (kind.ofValue (head.eval entry.locals))
      (tail.eval entry.locals) = (ref, heap) ∧
      PathEvidence pg P continuation (fun finish => normal finish.tail)
        (fun value finish => returned value finish.tail)
        (State.cons ref ⟨entry.locals, heap⟩) := by
  let allocated := entry.heap.cons (kind.ofValue (head.eval entry.locals)) (tail.eval entry.locals)
  exact ⟨allocated.1, allocated.2, rfl, (TotalWP.consNode_iff head tail continuation).mp h.1, h.2⟩

/-- A successful lookup binds one pair containing the typed head and shared tail. -/
theorem readNode {ref : Atom Γ (.node kind)}
    {continuation : Stmt signatures (.prod kind.toTy (.option (.node kind)) :: Γ) result}
    (h : PathEvidence pg P (.readNode ref continuation) normal returned entry) :
    ∃ head tail, entry.heap.node? kind (ref.eval entry.locals).object = some (head, tail) ∧
      PathEvidence pg P continuation (fun finish => normal finish.tail)
        (fun value finish => returned value finish.tail)
        (State.cons (kind.toValue head, tail) entry) := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  obtain ⟨head, tail, found, next⟩ := (TotalWP.readNode_iff ref continuation).mp wp
  exact ⟨head, tail, found, next, along head tail found⟩

/-- The slice binds the observed view in the original heap. -/
theorem slice {buffer : Atom Γ (.buffer kind)} {offset length : Atom Γ .nat}
    {continuation : Stmt signatures (.buffer kind :: Γ) result}
    (h : PathEvidence pg P (.slice buffer offset length continuation) normal returned entry) :
    ∃ view, (buffer.eval entry.locals).slice (offset.eval entry.locals)
      (length.eval entry.locals) = .ok view ∧
      PathEvidence pg P continuation (fun finish => normal finish.tail)
        (fun value finish => returned value finish.tail) (State.cons view entry) := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  obtain ⟨view, sliced, next⟩ := (TotalWP.slice_iff buffer offset length continuation).mp wp
  exact ⟨view, sliced, next, along view sliced⟩

/-- Only the selected branch receives path evidence. A present value adds one local. -/
theorem matchOption {τ : Ty} {value : Atom Γ (.option τ)}
    {noneBranch : Stmt signatures Γ result} {someBranch : Stmt signatures (τ :: Γ) result}
    (h : PathEvidence pg P (.matchOption value noneBranch someBranch) normal returned entry) :
    (value.eval entry.locals = none ∧ PathEvidence pg P noneBranch normal returned entry) ∨
    (∃ payload, value.eval entry.locals = some payload ∧
      PathEvidence pg P someBranch (fun finish => normal finish.tail)
        (fun value finish => returned value finish.tail) (State.cons payload entry)) := by
  obtain ⟨wp, along⟩ := h
  rw [Along] at along
  rw [TotalWP.matchOption_iff] at wp
  cases selected : value.eval entry.locals with
  | none =>
    rw [selected] at wp
    exact Or.inl ⟨rfl, wp, along.1 selected⟩
  | some payload =>
    rw [selected] at wp
    exact Or.inr ⟨payload, rfl, wp, along.2 payload selected⟩

end Complexity.Language.PathEvidence
