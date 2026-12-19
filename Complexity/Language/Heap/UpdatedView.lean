/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellObservation
import Complexity.Language.Heap.CellUpdate

/-!
# Whole-view observations after a single-cell update

Use `update.contents_after seen` to supply another call with its input
array at the actual intermediate heap, even when the views overlap.
-/

namespace Complexity.Language.Buffer

variable {τ : CellTy}

/-- Model a store through `xs` as observed through `ys`. Comparing absolute
locations keeps a store before the view distinct from a hit at index zero. -/
def afterStore (xs : Buffer τ) (i : Nat) (v : CellValue τ) (ys : Buffer τ)
    (b : Array (CellValue τ)) : Array (CellValue τ) :=
  b.mapIdx fun j old =>
    if (xs.object, xs.offset + i) = (ys.object, ys.offset + j) then v else old

@[simp]
theorem size_afterStore (xs : Buffer τ) (i : Nat) (v : CellValue τ) (ys : Buffer τ)
    (b : Array (CellValue τ)) : (xs.afterStore i v ys b).size = b.size := by
  simp [afterStore]

/-- Retain an ordinary total array expression in the postcondition.
The cell update itself still requires the in-bounds proof. -/
theorem CellUpdate.contents_setIfInBounds {xs : Buffer τ} {h finish : Heap}
    {a : Array (CellValue τ)} {i : Nat} {hi : i < a.size} {v : CellValue τ}
    (update : xs.CellUpdate h finish a i hi v) :
    xs.Contents finish (a.setIfInBounds i v) := by
  simpa only [Array.setIfInBounds_def, dif_pos hi] using update.contents

/-- Reconstruct the complete reader view from its original contents and
the writer's single-cell contract. No separation decision is required. -/
theorem CellUpdate.contents_after {xs ys : Buffer τ} {h finish : Heap}
    {a b : Array (CellValue τ)} {i : Nat} {hi : i < a.size} {v : CellValue τ}
    (update : xs.CellUpdate h finish a i hi v) (seen : ys.Contents h b) :
    ys.Contents finish (xs.afterStore i v ys b) := by
  apply Contents.of_read (seen.valid.mono update.frame.shape)
    ((size_afterStore ..).trans seen.size_eq)
  intro j hj
  have bound : j < b.size := by simpa only [size_afterStore] using hj
  simpa only [afterStore, Array.getElem_mapIdx] using
    update.frame.read_after_cell update.read (seen.read bound)

/-- Hand a previously valid index to a second operation on the updated view. -/
theorem CellUpdate.contents_after_at {xs ys : Buffer τ} {h finish : Heap}
    {a b : Array (CellValue τ)} {i j : Nat} {hi : i < a.size} {v : CellValue τ}
    (update : xs.CellUpdate h finish a i hi v) (seen : ys.Contents h b) (hj : j < b.size) :
    ys.Contents finish (xs.afterStore i v ys b) ∧ j < (xs.afterStore i v ys b).size :=
  ⟨update.contents_after seen, hj.trans_eq (size_afterStore xs i v ys b).symm⟩

end Complexity.Language.Buffer
