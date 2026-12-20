/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Replay
import Complexity.Language.Heap.Tree.Change
import Complexity.Language.Tactic.ObservationRules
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
  obtain ⟨next, afterRecursive, recEval, recTrace, changed⟩ := recursive.effect
  have childUnique := Tree.nodup_inorder_right unique
  obtain ⟨_, _, _, _, _, oldChild⟩ := Rep.node_iff.mp represented
  obtain ⟨afterUpdate, update, child⟩ :=
    changed.replace_right oldChild childUnique keysLeft keysRight leftRight
  have rebuilt := child.rebuild_right represented unique keysLeft keysRight leftRight rfl
  obtain ⟨afterFirst, firstRotation, firstStep⟩ :=
    rotateLeft_change key keys left right z y a b next rebuilt.represented
      (rebuilt.nodup unique) keysLeft keysRight leftRight
  have first := rebuilt.trans firstStep
  have search := search_right_right key query z y a b inner rootLt childLt
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    refine ⟨.node y (.node z a b) .nil, afterFirst, ?_, first.represented, ?_,
      first.frame⟩
    · expose_observations [represented, first] simp [Tree.rotateLeft_node, Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_pos rfl, if_pos rfl, searchDepth_nil]
      exact .zigRight y z a b .nil
  | node x c d =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    obtain ⟨finish, secondRotation, last⟩ :=
      rotateLeft_change key keys left right y x (.node z a b) c d first.represented
        (Change.nodup first unique) keysLeft keysRight leftRight
    have result := first.trans last
    refine ⟨.node x (.node y (.node z a b) c) d, finish, ?_, result.represented, ?_,
      result.frame⟩
    · expose_observations [represented, first] simp [Tree.rotateLeft_node, Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_neg innerNonempty, if_neg innerNonempty]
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
  obtain ⟨next, afterRecursive, recEval, recTrace, changed⟩ := recursive.effect
  have childUnique := Tree.nodup_inorder_right unique
  obtain ⟨_, _, _, _, _, oldChild⟩ := Rep.node_iff.mp represented
  obtain ⟨afterUpdate, update, child⟩ :=
    changed.replace_left oldChild childUnique keysLeft keysRight leftRight
  have search := search_right_left key query z y a inner d rootLt queryLtChild
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    have rebuilt := child.rebuild_right represented unique keysLeft keysRight leftRight rfl
    obtain ⟨finish, rotated, last⟩ :=
      rotateLeft_change key keys left right z y a .nil d rebuilt.represented unique
        keysLeft keysRight leftRight
    refine ⟨.node y (.node z a .nil) d, finish, ?_, last.represented, ?_,
      (rebuilt.trans last).frame⟩
    · expose_observations [represented, changed] simp [Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_pos rfl, if_pos rfl, searchDepth_nil]
      exact .zigRight y z a .nil d
  | node x b c =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    obtain ⟨afterChild, childRotation, rotation⟩ :=
      rotateRight_change key keys left right x y b c d child.represented
        (child.nodup childUnique) keysLeft keysRight leftRight
    have rotated := child.trans rotation
    obtain ⟨afterRootUpdate, rootUpdate, rebuilt⟩ :=
      Change.replace_right rotated represented unique keysLeft keysRight leftRight
    obtain ⟨finish, rootRotation, last⟩ :=
      rotateLeft_change key keys left right z x a b (.node y c d) rebuilt.represented
        (rebuilt.nodup unique) keysLeft keysRight leftRight
    have result := rebuilt.trans last
    refine ⟨.node x (.node z a b) (.node y c d), finish, ?_, result.represented, ?_,
      result.frame⟩
    · expose_observations [represented, changed] simp [Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_neg innerNonempty, if_neg innerNonempty]
      exact .zigZagRight recTrace

end AccessResult
end Complexity.Language.Examples.Splay
