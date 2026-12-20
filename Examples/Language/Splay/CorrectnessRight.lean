/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Tree.Change
import Examples.Language.Splay.CorrectnessBasic
import Examples.Language.Splay.RotationTree

/-!
# Right-going recursive cases of the actual splay program

The recursive call's represented subtree and precise cell frame are reattached
by the shared parent-link rules. The actual ensuing rotations produce the
mathematical splay trace and preserve every cell outside the original tree.
Empty recursive results take the implementation's single-rotation path.
-/

namespace Complexity.Language.Examples.Splay

open BufferTree

namespace AccessResult

variable {query : Nat}

/-- Right-right descent composes the recursive call, its real parent-link
write and one or two left rotations at their actual intermediate heaps. -/
theorem zig_zig_right (key : Nat → Nat) (keys left right : Buffer .nat)
    (z y : Nat) (a b inner : Tree Nat) {heap : Heap}
    (represented : Rep key keys left right heap (.node z a (.node y b inner)))
    (unique : (Tree.node z a (.node y b inner)).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) (rootLt : key z < query)
    (childLt : key y < query)
    (recursive : AccessResult key keys left right query inner heap) :
    AccessResult key keys left right query (.node z a (.node y b inner)) heap := by
  obtain ⟨next, afterRecursive, recEval, nextRep, recTrace, recFrame⟩ := recursive
  have changed : Change key keys left right heap inner afterRecursive next :=
    ⟨nextRep, recTrace.inorder_eq, recFrame⟩
  have childUnique := Tree.nodup_inorder_right unique
  obtain ⟨zNonzero, zKey, zLeft, zRight, aRep, oldChild⟩ := Rep.node_iff.mp represented
  obtain ⟨yNonzero, yKey, yLeft, yRight, bRep, innerRep⟩ := Rep.node_iff.mp oldChild
  obtain ⟨afterUpdate, update, child⟩ :=
    changed.replace_right oldChild childUnique keysLeft keysRight leftRight
  have rebuilt := child.rebuild_right represented unique keysLeft keysRight leftRight rfl
  obtain ⟨afterFirst, firstRotation, firstRep, firstFrame⟩ :=
    rotateLeft_rep key keys left right z y a b next rebuilt.represented
      (rebuilt.nodup unique) keysLeft keysRight leftRight
  have first := rebuilt.trans ⟨firstRep, Tree.inorder_rotateLeft _, firstFrame⟩
  simp only [Tree.rotateLeft_node] at firstRep
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    have readRemaining : afterFirst.read right y = .ok 0 := by
      cases firstRep with
      | node _ _ _ readRight _ _ => exact readRight
    refine ⟨.node y (.node z a b) .nil, afterFirst, ?_, firstRep, ?_,
      first.frame⟩
    · simp only [root] at recEval update
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, rootLt, Nat.not_lt_of_ge rootLt.le,
        zRight, yNonzero, yKey, childLt, yRight, recEval, update,
        firstRotation, readRemaining]
    · simpa only [searchFocus, searchDepth, if_pos rootLt, if_pos childLt,
        if_neg (Nat.not_lt_of_ge rootLt.le), if_neg (Nat.not_lt_of_ge childLt.le),
        Nat.zero_add] using SplayTrace.zigRight y z a b (.nil : Tree Nat)
  | node x c d =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    have readRemaining : afterFirst.read right y = .ok x := by
      cases firstRep with
      | node _ _ _ readRight _ _ => exact readRight
    have xNonzero : x ≠ 0 := nextRep.node_ne_zero (by simp)
    obtain ⟨finish, secondRotation, finalRep, finalFrame⟩ :=
      rotateLeft_rep key keys left right y x (.node z a b) c d firstRep
        (first.preserve List.Nodup unique) keysLeft keysRight leftRight
    have result := first.trans ⟨finalRep, Tree.inorder_rotateLeft _, finalFrame⟩
    refine ⟨.node x (.node y (.node z a b) c) d, finish, ?_, finalRep, ?_,
      result.frame⟩
    · simp only [root] at recEval update
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, rootLt, Nat.not_lt_of_ge rootLt.le,
        zRight, yNonzero, yKey, childLt, yRight, recEval, update,
        firstRotation, readRemaining, xNonzero, secondRotation]
    · have focused : searchFocus key query (.node z a (.node y b inner)) =
          searchFocus key query inner := by
        rw [searchFocus_right key query z a (.node y b inner) rootLt (by simp),
          searchFocus_right key query y b inner childLt innerNonempty]
      have depth : searchDepth key query (.node z a (.node y b inner)) =
          searchDepth key query inner + 2 := by
        rw [searchDepth_right key query z a (.node y b inner) rootLt (by simp),
          searchDepth_right key query y b inner childLt innerNonempty]
      rw [focused, depth]
      exact .zigZigRight recTrace

/-- Right-left descent reattaches the actual recursive result, rotates the
child only when nonempty, updates the root link and performs the final rotation. -/
theorem zig_zag_right (key : Nat → Nat) (keys left right : Buffer .nat)
    (z y : Nat) (a inner d : Tree Nat) {heap : Heap}
    (represented : Rep key keys left right heap (.node z a (.node y inner d)))
    (unique : (Tree.node z a (.node y inner d)).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) (rootLt : key z < query)
    (queryLtChild : query < key y)
    (recursive : AccessResult key keys left right query inner heap) :
    AccessResult key keys left right query (.node z a (.node y inner d)) heap := by
  obtain ⟨next, afterRecursive, recEval, nextRep, recTrace, recFrame⟩ := recursive
  have changed : Change key keys left right heap inner afterRecursive next :=
    ⟨nextRep, recTrace.inorder_eq, recFrame⟩
  have childUnique := Tree.nodup_inorder_right unique
  obtain ⟨zNonzero, zKey, zLeft, zRight, aRep, oldChild⟩ := Rep.node_iff.mp represented
  obtain ⟨yNonzero, yKey, yLeft, yRight, innerRep, dRep⟩ := Rep.node_iff.mp oldChild
  obtain ⟨afterUpdate, update, child⟩ :=
    changed.replace_left oldChild childUnique keysLeft keysRight leftRight
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    have rebuilt := child.rebuild_right represented unique keysLeft keysRight leftRight rfl
    obtain ⟨finish, rotated, finalRep, rotationFrame⟩ :=
      rotateLeft_rep key keys left right z y a .nil d rebuilt.represented unique
        keysLeft keysRight leftRight
    refine ⟨.node y (.node z a .nil) d, finish, ?_, finalRep, ?_,
      rebuilt.frame.trans rotationFrame⟩
    · simp only [root] at recEval update
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, rootLt, Nat.not_lt_of_ge rootLt.le,
        zRight, yNonzero, yKey, queryLtChild, Nat.not_lt_of_ge queryLtChild.le,
        yLeft, recEval, update, rotated]
    · simpa only [searchFocus, searchDepth, if_pos rootLt, if_pos queryLtChild,
        if_neg (Nat.not_lt_of_ge rootLt.le), Nat.zero_add] using
        SplayTrace.zigRight y z a (.nil : Tree Nat) d
  | node x b c =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    have xNonzero : x ≠ 0 := nextRep.node_ne_zero (by simp)
    obtain ⟨afterChild, childRotation, rotatedChild, rotationFrame⟩ :=
      rotateRight_rep key keys left right x y b c d child.represented
        (child.nodup childUnique) keysLeft keysRight leftRight
    have rotated := child.trans ⟨rotatedChild, Tree.inorder_rotateRight _, rotationFrame⟩
    obtain ⟨afterRootUpdate, rootUpdate, rebuilt⟩ :=
      Change.replace_right rotated represented unique keysLeft keysRight leftRight
    obtain ⟨finish, rootRotation, finalRep, rotationFrame⟩ :=
      rotateLeft_rep key keys left right z x a b (.node y c d) rebuilt.represented
        (rebuilt.nodup unique) keysLeft keysRight leftRight
    have result := rebuilt.trans ⟨finalRep, Tree.inorder_rotateLeft _, rotationFrame⟩
    refine ⟨.node x (.node z a b) (.node y c d), finish, ?_, finalRep, ?_,
      result.frame⟩
    · simp only [Tree.rotateRight_node, root] at recEval update rootUpdate
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, rootLt, Nat.not_lt_of_ge rootLt.le,
        zRight, yNonzero, yKey, queryLtChild, Nat.not_lt_of_ge queryLtChild.le,
        yLeft, recEval, update, xNonzero, childRotation, rootUpdate, rootRotation]
    · have focused : searchFocus key query (.node z a (.node y inner d)) =
          searchFocus key query inner := by
        rw [searchFocus_right key query z a (.node y inner d) rootLt (by simp),
          searchFocus_left key query y inner d queryLtChild innerNonempty]
      have depth : searchDepth key query (.node z a (.node y inner d)) =
          searchDepth key query inner + 2 := by
        rw [searchDepth_right key query z a (.node y inner d) rootLt (by simp),
          searchDepth_left key query y inner d queryLtChild innerNonempty]
      rw [focused, depth]
      exact .zigZagRight recTrace

end AccessResult
end Complexity.Language.Examples.Splay
