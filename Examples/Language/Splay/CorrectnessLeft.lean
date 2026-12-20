/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.CorrectnessBasic
import Complexity.Language.Heap.Tree.Change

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
  obtain ⟨next, afterRecursive, recEval, nextRep, recTrace, recFrame⟩ := recursive
  have childUnique := Tree.nodup_inorder_left unique
  obtain ⟨zNonzero, zKey, zLeft, _, oldChild, _⟩ := Rep.node_iff.mp represented
  obtain ⟨yNonzero, yKey, yLeft, _, _, _⟩ := Rep.node_iff.mp oldChild
  have descent : Change key keys left right heap inner afterRecursive next :=
    ⟨nextRep, recTrace.inorder_eq, recFrame⟩
  obtain ⟨afterUpdate, update, child⟩ :=
    descent.replace_left oldChild childUnique keysLeft keysRight leftRight
  have rebuilt := child.rebuild_left represented unique keysLeft keysRight leftRight rfl
  obtain ⟨afterFirst, firstRotation, firstRep, firstFrame⟩ :=
    rotateRight_rep key keys left right y z next c d rebuilt.represented
      (rebuilt.nodup unique) keysLeft keysRight leftRight
  have first := rebuilt.trans ⟨firstRep, Tree.inorder_rotateRight _, firstFrame⟩
  have readRemaining : afterFirst.read left y = .ok (root next) :=
    (Rep.node_iff.mp firstRep).2.2.1
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    refine ⟨.node y .nil (.node z c d), afterFirst, ?_, firstRep, ?_, first.frame⟩
    · simp only [root] at recEval update readRemaining
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, queryLtRoot, zLeft, yNonzero, yKey,
        queryLtChild, yLeft, recEval, update, firstRotation, readRemaining]
    · rw [searchFocus_left key query z (.node y .nil c) d queryLtRoot (by simp),
        searchFocus_left_nil key query y c queryLtChild,
        searchDepth_left key query z (.node y .nil c) d queryLtRoot (by simp),
        searchDepth_left_nil key query y c queryLtChild]
      exact .zigLeft y z .nil c d
  | node x a b =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    have xNonzero : x ≠ 0 := nextRep.node_ne_zero (by simp)
    obtain ⟨finish, secondRotation, finalRep, finalFrame⟩ :=
      rotateRight_rep key keys left right x y a b (.node z c d) firstRep
        (first.preserve List.Nodup unique) keysLeft keysRight leftRight
    have result := first.trans ⟨finalRep, Tree.inorder_rotateRight _, finalFrame⟩
    refine ⟨.node x a (.node y b (.node z c d)), finish, ?_, finalRep, ?_, result.frame⟩
    · simp only [root] at recEval update readRemaining
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, queryLtRoot, zLeft, yNonzero, yKey,
        queryLtChild, yLeft, recEval, update, firstRotation, readRemaining,
        xNonzero, secondRotation]
    · have focused : searchFocus key query (.node z (.node y inner c) d) =
          searchFocus key query inner := by
        rw [searchFocus_left key query z (.node y inner c) d queryLtRoot (by simp),
          searchFocus_left key query y inner c queryLtChild innerNonempty]
      have depth : searchDepth key query (.node z (.node y inner c) d) =
          searchDepth key query inner + 2 := by
        rw [searchDepth_left key query z (.node y inner c) d queryLtRoot (by simp),
          searchDepth_left key query y inner c queryLtChild innerNonempty]
      rw [focused, depth]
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
  obtain ⟨next, afterRecursive, recEval, nextRep, recTrace, recFrame⟩ := recursive
  have childUnique := Tree.nodup_inorder_left unique
  obtain ⟨zNonzero, zKey, zLeft, _, oldChild, _⟩ := Rep.node_iff.mp represented
  obtain ⟨yNonzero, yKey, _, yRight, _, _⟩ := Rep.node_iff.mp oldChild
  have descent : Change key keys left right heap inner afterRecursive next :=
    ⟨nextRep, recTrace.inorder_eq, recFrame⟩
  obtain ⟨afterUpdate, update, child⟩ :=
    descent.replace_right oldChild childUnique keysLeft keysRight leftRight
  cases next with
  | nil =>
    have empty : inner = .nil := recTrace.eq_nil_iff.mp rfl
    subst inner
    have rebuilt := child.rebuild_left represented unique keysLeft keysRight leftRight rfl
    obtain ⟨finish, rotated, finalRep, rotationFrame⟩ :=
      rotateRight_rep key keys left right y z a .nil d rebuilt.represented unique
        keysLeft keysRight leftRight
    refine ⟨.node y a (.node z .nil d), finish, ?_, finalRep, ?_,
      rebuilt.frame.trans rotationFrame⟩
    · simp only [root] at recEval update
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, queryLtRoot, zLeft, yNonzero, yKey,
        childLtQuery, Nat.not_lt_of_ge childLtQuery.le, yRight, recEval, update, rotated]
    · rw [searchFocus_left key query z (.node y a .nil) d queryLtRoot (by simp),
        searchFocus_right_nil key query y a childLtQuery,
        searchDepth_left key query z (.node y a .nil) d queryLtRoot (by simp),
        searchDepth_right_nil key query y a childLtQuery]
      exact .zigLeft y z a .nil d
  | node x b c =>
    have innerNonempty : inner ≠ .nil := by
      intro empty
      have impossible := recTrace.eq_nil_iff.mpr empty
      cases impossible
    have xNonzero : x ≠ 0 := nextRep.node_ne_zero (by simp)
    obtain ⟨afterChild, childRotation, rotatedChild, rotationFrame⟩ :=
      rotateLeft_rep key keys left right y x a b c child.represented
        (child.nodup childUnique) keysLeft keysRight leftRight
    have rotated := child.trans ⟨rotatedChild, Tree.inorder_rotateLeft _, rotationFrame⟩
    obtain ⟨afterRootUpdate, rootUpdate, rebuilt⟩ :=
      Change.replace_left rotated represented unique keysLeft keysRight leftRight
    obtain ⟨finish, rootRotation, finalRep, finalFrame⟩ :=
      rotateRight_rep key keys left right x z (.node y a b) c d rebuilt.represented
        (rebuilt.nodup unique) keysLeft keysRight leftRight
    have result := rebuilt.trans ⟨finalRep, Tree.inorder_rotateRight _, finalFrame⟩
    refine ⟨.node x (.node y a b) (.node z c d), finish, ?_, finalRep, ?_, result.frame⟩
    · simp only [Tree.rotateLeft_node, root] at recEval update rootUpdate
      rw [Implementation.splay_eq]
      simp [source_eval, zNonzero, zKey, queryLtRoot, zLeft, yNonzero, yKey,
        childLtQuery, Nat.not_lt_of_ge childLtQuery.le, yRight, recEval, update,
        xNonzero, childRotation, rootUpdate, rootRotation]
    · have focused : searchFocus key query (.node z (.node y a inner) d) =
          searchFocus key query inner := by
        rw [searchFocus_left key query z (.node y a inner) d queryLtRoot (by simp),
          searchFocus_right key query y a inner childLtQuery innerNonempty]
      have depth : searchDepth key query (.node z (.node y a inner) d) =
          searchDepth key query inner + 2 := by
        rw [searchDepth_left key query z (.node y a inner) d queryLtRoot (by simp),
          searchDepth_right key query y a inner childLtQuery innerNonempty]
      rw [focused, depth]
      exact .zigZagLeft recTrace

end AccessResult
end Complexity.Language.Examples.Splay
