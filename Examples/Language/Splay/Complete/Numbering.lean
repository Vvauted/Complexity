/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Data.Tree.Basic
import Complexity.Computability.Ram.Compiler.Language.Encoding

/-!
# Dense node identifiers for splay inputs

Assign consecutive identifiers in inorder, starting at one to reserve zero for
empty children. The original inorder list decodes these positions even when
several nodes have the same key. No search-tree invariant is needed.
-/

namespace Complexity.Language.Examples.Splay.Complete

open Ram.LanguageCompiler

/-- Replace each key by its inorder position, counting from `start`. -/
def inorderIds : Tree Nat → Nat → Tree Nat
  | .nil, _ => .nil
  | .node _ l r, start =>
    let root := start + l.numNodes
    .node root (inorderIds l start) (inorderIds r (root + 1))

/-- The assigned interval contains exactly one identifier for each node. -/
theorem inorderIds_inorder (t : Tree Nat) (start : Nat) :
    (inorderIds t start).inorder = List.range' start t.numNodes := by
  induction t generalizing start with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [inorderIds, Tree.inorder, ihl, ihr, Tree.numNodes]
    rw [Nat.add_assoc l.numNodes r.numNodes 1, ← List.range'_append,
      Nat.one_mul, List.range'_succ]

private theorem decode (t : Tree Nat) (start : Nat) (key : Nat → Nat)
    (h : (inorderIds t start).inorder.map key = t.inorder) :
    (inorderIds t start).map key = t := by
  induction t generalizing start with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [inorderIds, Tree.inorder, List.map_append, List.map_cons] at h
    obtain ⟨left, tail⟩ := List.append_inj h (by rw [List.length_map, inorderIds_inorder,
      List.length_range', Tree.length_inorder])
    obtain ⟨root, right⟩ := List.cons.inj tail
    simp only [inorderIds, Tree.map, root, ihl _ left, ihr _ right]

/-- Every key tree has a dense positive numbering that decodes to the entire
original tree, including both child positions at each node. -/
theorem number (t : Tree Nat) :
    ∃ (initial : Tree Nat) (key : Nat → Nat),
      initial.numNodes = t.numNodes ∧
      initial.inorder.map key = t.inorder ∧
      initial.inorder.Nodup ∧
      (∀ id ∈ initial.inorder, 0 < id ∧ id ≤ initial.numNodes) ∧
      initial.map key = t := by
  let key := fun id : Nat => t.inorder[id - 1]?.getD 0
  have size : (inorderIds t 1).numNodes = t.numNodes := by
    rw [← Tree.length_inorder (inorderIds t 1), inorderIds_inorder, List.length_range']
  have keys : (inorderIds t 1).inorder.map key = t.inorder := by
    rw [inorderIds_inorder]
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, key, Nat.add_comm 1 i,
      Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨inorderIds t 1, key, size, keys, ?_, ?_, decode t 1 key keys⟩
  · rw [inorderIds_inorder]
    exact List.nodup_range'
  · rw [size, inorderIds_inorder]
    intro id member
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp member
    omega

end Complexity.Language.Examples.Splay.Complete
