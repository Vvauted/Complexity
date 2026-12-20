/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.CorrectnessBasic
import Complexity.Language.Eval.Replay
import Complexity.Language.Heap.Tree.Change
import Complexity.Language.Tactic.ObservationRules

/-!
# Left-going recursive cases of the actual splay program

The recursive subtree contract composes through shared parent-link and rotation
rules. Each source store and call retains its actual intermediate heap. The
mathematical certificate records a single zig for an empty grandchild and the
appropriate double rotation otherwise, without changing the executed program.
-/

namespace Complexity.Language.Examples.Splay

open BufferTree

namespace AccessResult

variable {query : Nat}

/-- Left-left descent reattaches its recursive result and performs the actual
one- or two-rotation branch selected by the returned subtree. -/
theorem zig_zig_left (key : Nat → Nat) (keys left right : Buffer .nat)
    (z y : Nat) (inner c d : Tree Nat) {heap : Heap}
    (represented : Rep key keys left right heap (.node z (.node y inner c) d))
    (unique : (Tree.node z (.node y inner c) d).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) (queryLtRoot : query < key z)
    (queryLtChild : query < key y)
    (recursive : AccessResult key keys left right query inner heap) :
    AccessResult key keys left right query (.node z (.node y inner c) d) heap := by
  obtain ⟨next, afterRecursive, recEval, recTrace, changed⟩ := recursive.effect
  have childUnique := Tree.nodup_inorder_left unique
  obtain ⟨_, _, _, _, oldChild, _⟩ := Rep.node_iff.mp represented
  obtain ⟨afterUpdate, update, child⟩ :=
    changed.replace_left oldChild childUnique keysLeft keysRight leftRight
  have rebuilt := child.rebuild_left represented unique keysLeft keysRight leftRight rfl
  obtain ⟨afterFirst, firstRotation, firstStep⟩ :=
    rotateRight_change key keys left right y z next c d rebuilt.represented
      (rebuilt.nodup unique) keysLeft keysRight leftRight
  have first := rebuilt.trans firstStep
  have search := search_left_left key query z y inner c d queryLtRoot queryLtChild
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    refine ⟨.node y .nil (.node z c d), afterFirst, ?_, first.represented, ?_, first.frame⟩
    · expose_observations [represented, first] simp [Tree.rotateRight_node, Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_pos rfl, if_pos rfl, searchDepth_nil]
      exact .zigLeft y z .nil c d
  | node x a b =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    obtain ⟨finish, secondRotation, last⟩ :=
      rotateRight_change key keys left right x y a b (.node z c d) first.represented
        (Change.nodup first unique) keysLeft keysRight leftRight
    have result := first.trans last
    refine ⟨.node x a (.node y b (.node z c d)), finish, ?_, result.represented, ?_,
      result.frame⟩
    · expose_observations [represented, first] simp [Tree.rotateRight_node, Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_neg innerNonempty, if_neg innerNonempty]
      exact .zigZigLeft recTrace

/-- Left-right descent rotates the returned child when nonempty and reconnects
it before the final root rotation; every write is a source-program write. -/
theorem zig_zag_left (key : Nat → Nat) (keys left right : Buffer .nat)
    (z y : Nat) (a inner d : Tree Nat) {heap : Heap}
    (represented : Rep key keys left right heap (.node z (.node y a inner) d))
    (unique : (Tree.node z (.node y a inner) d).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) (queryLtRoot : query < key z)
    (childLtQuery : key y < query)
    (recursive : AccessResult key keys left right query inner heap) :
    AccessResult key keys left right query (.node z (.node y a inner) d) heap := by
  obtain ⟨next, afterRecursive, recEval, recTrace, changed⟩ := recursive.effect
  have childUnique := Tree.nodup_inorder_left unique
  obtain ⟨_, _, _, _, oldChild, _⟩ := Rep.node_iff.mp represented
  obtain ⟨afterUpdate, update, child⟩ :=
    changed.replace_right oldChild childUnique keysLeft keysRight leftRight
  have search := search_left_right key query z y a inner d queryLtRoot childLtQuery
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    have rebuilt := child.rebuild_left represented unique keysLeft keysRight leftRight rfl
    obtain ⟨finish, rotated, last⟩ :=
      rotateRight_change key keys left right y z a .nil d rebuilt.represented unique
        keysLeft keysRight leftRight
    refine ⟨.node y a (.node z .nil d), finish, ?_, last.represented, ?_,
      (rebuilt.trans last).frame⟩
    · expose_observations [represented, changed] simp [Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_pos rfl, if_pos rfl, searchDepth_nil]
      exact .zigLeft y z a .nil d
  | node x b c =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    obtain ⟨afterChild, childRotation, rotation⟩ :=
      rotateLeft_change key keys left right y x a b c child.represented
        (child.nodup childUnique) keysLeft keysRight leftRight
    have rotated := child.trans rotation
    obtain ⟨afterRootUpdate, rootUpdate, rebuilt⟩ :=
      Change.replace_left rotated represented unique keysLeft keysRight leftRight
    obtain ⟨finish, rootRotation, last⟩ :=
      rotateRight_change key keys left right x z (.node y a b) c d rebuilt.represented
        (rebuilt.nodup unique) keysLeft keysRight leftRight
    have result := rebuilt.trans last
    refine ⟨.node x (.node y a b) (.node z c d), finish, ?_, result.represented, ?_,
      result.frame⟩
    · expose_observations [represented, changed] simp [Rep.node_iff]
      source_replay Implementation.splay_eq
    · rw [search.focus, search.depth, if_neg innerNonempty, if_neg innerNonempty]
      exact .zigZagLeft recTrace

end AccessResult
end Complexity.Language.Examples.Splay
