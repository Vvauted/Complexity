/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Data.Array.MapIdx
import Complexity.Language.Heap

/-!
# In-place maps of borrowed buffers

`Buffer.MapPrefix` relates the current heap to an original array and a cursor.
The traversal supplies the element function and proves that the actual write
stores its result. Each step advances the cursor and frames disjoint views.
-/

namespace Complexity.Language.Buffer

/-- The first `i` cells have been mapped by `f`. The rest retain their original values. -/
def MapPrefix {τ : CellTy} (xs : Buffer τ) (original : Array (CellValue τ))
    (f : CellValue τ → CellValue τ) (i : Nat) (heap : Heap) : Prop :=
  i ≤ original.size ∧
    xs.Contents heap (original.mapIdx fun j x => if j < i then f x else x)

namespace MapPrefix

variable {τ : CellTy} {xs : Buffer τ} {original : Array (CellValue τ)}
    {f : CellValue τ → CellValue τ} {i j : Nat} {h h' : Heap} {v : CellValue τ}

/-- An observation of the original array starts the map at cursor zero. -/
theorem zero (seen : xs.Contents h original) : xs.MapPrefix original f 0 h := by
  refine ⟨Nat.zero_le _, ?_⟩
  convert seen using 1
  apply Array.ext (by simp)
  intro j _ _
  simp

/-- The cursor uses the same extent as the actual view. -/
theorem size_eq (p : xs.MapPrefix original f i h) : original.size = xs.length := by
  simpa only [Array.size_mapIdx] using p.2.size_eq

/-- At the end of the view the whole array has been mapped. -/
theorem done (p : xs.MapPrefix original f i h) (full : original.size ≤ i) :
    xs.Contents h (original.map f) := by
  convert p.2 using 1
  apply Array.ext (by simp)
  intro j hj _
  have before : j < i := Nat.lt_of_lt_of_le (by simpa only [Array.size_map] using hj) full
  simp only [Array.getElem_map, Array.getElem_mapIdx, if_pos before]

/-- Every in-bounds cell from the cursor onward still reads as in the original array. -/
theorem read_of_le (p : xs.MapPrefix original f i h) (hij : i ≤ j) (hj : j < original.size) :
    h.read xs j = .ok original[j] := by
  rw [p.2.read (index := j) (by simpa only [Array.size_mapIdx] using hj)]
  simp only [Array.getElem_mapIdx, if_neg (Nat.not_lt.mpr hij)]

/-- The next read returns the original element. -/
theorem read (p : xs.MapPrefix original f i h) (hi : i < original.size) :
    h.read xs i = .ok original[i] :=
  p.read_of_le (Nat.le_refl i) hi

/-- Supply the current array and index witnesses for a read followed by a write. -/
theorem next (p : xs.MapPrefix original f i h) (hi : i < original.size) :
    ∃ values : Array (CellValue τ), ∃ bound : i < values.size,
      xs.Contents h values ∧ values[i] = original[i] := by
  refine ⟨_, by simpa only [Array.size_mapIdx] using hi, p.2, ?_⟩
  simp only [Array.getElem_mapIdx, Nat.lt_irrefl, if_false]

/-- A successful write of the specified value advances the mapped prefix and
preserves observations of disjoint views at the actual final heap. -/
theorem advance (p : xs.MapPrefix original f i h) (hi : i < original.size)
    (written : h.write xs i v = .ok h') (eq : v = f original[i]) :
    xs.MapPrefix original f (i + 1) h' ∧ xs.PreservesOutside h h' := by
  subst v
  refine ⟨⟨hi, ?_⟩, PreservesOutside.write written⟩
  simpa only [Array.set_mapIdx_ite_lt f hi] using p.2.write written

end MapPrefix

end Complexity.Language.Buffer
