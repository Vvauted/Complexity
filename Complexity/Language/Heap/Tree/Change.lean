/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Change
import Complexity.Language.Heap.Tree.Update

/-!
# Changes to represented trees

A change conserves the inorder list and frames cells outside the original links.
A parent can reuse its stored link exactly when the child keeps its root.
Otherwise the replacement rules supply a successful write at the child's final heap.
-/

namespace Complexity.Language.BufferTree

/-- A represented result with the original inorder and a frame for both link columns. -/
abbrev Change (key : Nat → Nat) (keys left right : Buffer .nat)
    (initial : Heap) (before : Tree Nat) (finish : Heap) (after : Tree Nat) : Prop :=
  Heap.Change (Rep key keys left right) Tree.inorder (linksFor left right)
    initial before finish after

namespace Change

variable {key : Nat → Nat} {keys left right : Buffer .nat} {initial middle : Heap}
variable {a b next : Tree Nat} {id : Nat}

/-- Transport identifier uniqueness along a change. -/
theorem nodup (change : Change key keys left right initial a middle next)
    (unique : a.inorder.Nodup) : next.inorder.Nodup :=
  change.preserve List.Nodup unique

/-- Write the new left root and include that store in the parent frame. -/
theorem replace_left (change : Change key keys left right initial a middle next)
    (parent : Rep key keys left right initial (.node id a b))
    (unique : (Tree.node id a b).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) :
    ∃ finish, middle.write left id (root next) = .ok finish ∧
      Change key keys left right initial (.node id a b) finish (.node id next b) := by
  obtain ⟨finish, written, represented, frame⟩ :=
    parent.replace_left_after unique keysLeft keysRight leftRight
      change.represented change.same change.frame
  exact ⟨finish, written, represented,
    congrArg (fun xs => xs ++ id :: b.inorder) change.same, frame⟩

/-- Write the new right root and include that store in the parent frame. -/
theorem replace_right (change : Change key keys left right initial b middle next)
    (parent : Rep key keys left right initial (.node id a b))
    (unique : (Tree.node id a b).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) :
    ∃ finish, middle.write right id (root next) = .ok finish ∧
      Change key keys left right initial (.node id a b) finish (.node id a next) := by
  obtain ⟨finish, written, represented, frame⟩ :=
    parent.replace_right_after unique keysLeft keysRight leftRight
      change.represented change.same change.frame
  exact ⟨finish, written, represented,
    congrArg (fun xs => a.inorder ++ id :: xs) change.same, frame⟩

/-- Keep the left link when the changed subtree retains its root. -/
theorem rebuild_left (change : Change key keys left right initial a middle next)
    (parent : Rep key keys left right initial (.node id a b))
    (unique : (Tree.node id a b).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) (sameRoot : root next = root a) :
    Change key keys left right initial (.node id a b) middle (.node id next b) :=
  ⟨parent.rebuild_left unique keysLeft keysRight leftRight
      change.represented sameRoot change.frame,
    congrArg (fun xs => xs ++ id :: b.inorder) change.same,
    change.frame.mono (linkCells_mono (Tree.inorder_left_subset id a b))⟩

/-- Keep the right link when the changed subtree retains its root. -/
theorem rebuild_right (change : Change key keys left right initial b middle next)
    (parent : Rep key keys left right initial (.node id a b))
    (unique : (Tree.node id a b).inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) (sameRoot : root next = root b) :
    Change key keys left right initial (.node id a b) middle (.node id a next) :=
  ⟨parent.rebuild_right unique keysLeft keysRight leftRight
      change.represented sameRoot change.frame,
    congrArg (fun xs => a.inorder ++ id :: xs) change.same,
    change.frame.mono (linkCells_mono (Tree.inorder_right_subset id a b))⟩

end Change

end Complexity.Language.BufferTree
