/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.FrameRules
import Complexity.Language.Syntax.Induction
import Examples.Language.Splay.Rotation

/-!
# A frame for every successful in-place splay

The footprint uses the two child views exactly as passed, even if they
overlap. The source equation suffices for this frame without a tree
representation. A caller protecting the keys must still separate them
from both sets of child cells.
-/

namespace Complexity.Language.Examples.Splay

/-- Absolute cells of the two writable views, including their offsets. -/
def childCells (left right : Buffer .nat) : Set (Nat × Nat) :=
  {p | ∃ view : Buffer .nat, (view = left ∨ view = right) ∧
    ∃ i, i < view.length ∧ (view.object, view.offset + i) = p}

variable {keys left right : Buffer .nat} {root key result : Nat} {initial finish : Heap}

private theorem extend_left {heap : Heap} {i v : Nat}
    (prior : Heap.PreservesOutside (childCells left right) initial heap)
    (written : heap.write left i v = .ok finish) :
    Heap.PreservesOutside (childCells left right) initial finish :=
  prior.trans (Heap.PreservesOutside.write written
    ⟨left, .inl rfl, i, (Heap.write_bounds written).1, rfl⟩)

private theorem extend_right {heap : Heap} {i v : Nat}
    (prior : Heap.PreservesOutside (childCells left right) initial heap)
    (written : heap.write right i v = .ok finish) :
    Heap.PreservesOutside (childCells left right) initial finish :=
  prior.trans (Heap.PreservesOutside.write written
    ⟨right, .inr rfl, i, (Heap.write_bounds written).1, rfl⟩)

private theorem rotateRight_frame
    (success : Implementation.rotateRight left right root initial =
      Part.some (.ok result, finish)) :
    Heap.PreservesOutside (childCells left right) initial finish := by
  induction success using Implementation.rotateRight.induct_eval
  rename_i first _ second _
  exact extend_right (extend_left (.refl _ _) first) second

private theorem rotateLeft_frame
    (success : Implementation.rotateLeft left right root initial =
      Part.some (.ok result, finish)) :
    Heap.PreservesOutside (childCells left right) initial finish := by
  induction success using Implementation.rotateLeft.induct_eval
  rename_i first _ second _
  exact extend_left (extend_right (.refl _ _) first) second

/-- A successful access preserves heap shape and every read outcome outside
the child views. Recursive hypotheses end at the heap used for reattachment.
Each subsequent rotation starts at the heap returned by the preceding effect. -/
theorem splay_frame
    (success : Implementation.splay keys left right root key initial =
      Part.some (.ok result, finish)) :
    Heap.PreservesOutside (childCells left right) initial finish := by
  induction success using Implementation.splay.induct_eval
  all_goals
    first
    | exact Heap.PreservesOutside.refl _ _
    | grind (splits := 0) only [→ rotateRight_frame, → rotateLeft_frame,
        → Heap.PreservesOutside.trans, → extend_left, → extend_right]

/-- The keys or any other disjoint slice retain their entire contents. -/
theorem splay_contents {τ : CellTy} {view : Buffer τ} {values : Array (CellValue τ)}
    (success : Implementation.splay keys left right root key initial =
      Part.some (.ok result, finish))
    (observed : view.Contents initial values)
    (outsideLeft : left.Disjoint view) (outsideRight : right.Disjoint view) :
    view.Contents finish values := by
  apply (splay_frame success).contents observed
  rintro i hi ⟨writer, rfl | rfl, j, hj, same⟩
  · exact outsideLeft.location_ne hj hi same
  · exact outsideRight.location_ne hj hi same

-- A reattachment must start at the recursive call's returned heap.
example {next : Heap} {i : Nat}
    (success : Implementation.splay keys left right root key initial =
      Part.some (.ok result, finish))
    (_stale : initial.write left i result = .ok next)
    (current : finish.write left i result = .ok next) :
    Heap.PreservesOutside (childCells left right) initial next := by
  fail_if_success exact extend_left (splay_frame success) _stale
  exact extend_left (splay_frame success) current

/-- Without separation a right rotation can overwrite the root key. -/
theorem splay_alias_changes_key :
    ∃ (xs ys : Buffer .nat) (start stop : Heap),
      Implementation.splay xs xs ys 2 0 start = Part.some (.ok 1, stop) ∧
      start.read xs 2 = .ok 1 ∧ stop.read xs 2 = .ok 0 := by
  let xs : Buffer .nat := ⟨0, 0, 3⟩
  let ys : Buffer .nat := ⟨1, 0, 3⟩
  let start : Heap := ⟨#[.buffer .nat #[0, 0, 1], .buffer .nat #[0, 0, 0]]⟩
  let mid : Heap := ⟨#[.buffer .nat #[0, 0, 0], .buffer .nat #[0, 0, 0]]⟩
  let stop : Heap := ⟨#[.buffer .nat #[0, 0, 0], .buffer .nat #[0, 2, 0]]⟩
  have parent : start.read xs 2 = .ok 1 := rfl
  have child : start.read xs 1 = .ok 0 := rfl
  have rotated := rotateRight_eval_of_accesses xs ys 2 1 0
    (initial := start) (between := mid) (finish := stop) parent rfl rfl rfl
  refine ⟨xs, ys, start, stop, ?_, parent, rfl⟩
  source_replay Implementation.splay_eq

end Complexity.Language.Examples.Splay
