/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Syntax.Induction
import Complexity.Language.Heap.FrameRules
import Complexity.Language.Heap.ReadPredicate

/-!
# Observing allocation through generated execution induction

A slice and its parent share a cell. A recursive copy reads the old
chain and builds its result on the heap returned by the recursive call.
Both proofs start from a successful source invocation.
-/

namespace Complexity.Language.Examples.HeapInduction

source_program Storage where
  def putLast (i : Nat) (x : Nat) : Nat := do
    let xs ← Buffer.alloc (i + 1) 0
    let last ← xs.slice i 1
    last.set 0 x
    let y ← xs.get i
    return y

  def copy (root : Option (NodeRef Nat)) : Option (NodeRef Nat) := do
    match root with
    | none => return none
    | some ref =>
      let fields ← ref.read
      let rest ← copy fields.2
      let fresh ← NodeRef.cons fields.1 rest
      return some fresh

variable {h f : Heap}

/-- A write through the one-cell slice is visible through the whole
buffer. Every object present on entry retains its exact contents. -/
theorem putLast_of_success {i x v : Nat}
    (success : Storage.putLast i x h = Part.some (.ok v, f)) :
    v = x ∧ List.IsPrefix h.objects.toList f.objects.toList := by
  induction success using Storage.putLast.induct_eval with
  | case1 i x h xs a allocated last sliced f written v loaded =>
    obtain ⟨obj, offset, _⟩ := Buffer.slice_bounds sliced
    refine ⟨Heap.read_after_hit written loaded (Prod.ext obj offset), ?_⟩
    exact Heap.objects_prefix_write (Heap.prefix_of_alloc allocated)
      (obj.trans (Heap.alloc_bounds allocated).1).symm.le written

/-- Successful copying witnesses a finite input list. The result has the
same contents, with one fresh object per element and all old objects intact. -/
theorem copy_of_success {root out : Option (NodeRef .nat)}
    (success : Storage.copy root h = Part.some (.ok out, f)) :
    List.IsPrefix h.objects.toList f.objects.toList ∧
      ∃ xs, NodeRef.Contents h root xs ∧ NodeRef.Contents f out xs ∧
        f.objects.size = h.objects.size + xs.length := by
  induction success using Storage.copy.induct_eval with
  | case1 root h selected =>
    subst root
    exact ⟨List.prefix_refl _, [], .nil, .nil, rfl⟩
  | case2 root h ref selected head tail found rest k _ ih fresh f linked =>
    subst root
    obtain ⟨kept, xs, before, after, size⟩ := ih
    have extended := k.objects_prefix_cons (τ := .nat) head rest
    have stored := k.node?_cons_new (τ := .nat) head rest
    have count := k.cons_size (τ := .nat) head rest
    rw [linked] at extended stored count
    refine ⟨kept.trans extended, head :: xs, .cons found before,
      .cons stored (after.mono_prefix extended), ?_⟩
    exact count.trans (by rw [size, List.length_cons, Nat.add_assoc])

end Complexity.Language.Examples.HeapInduction
