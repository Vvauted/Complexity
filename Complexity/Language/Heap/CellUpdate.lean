/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame

/-!
# Single-cell effects on borrowed buffers

`Buffer.CellUpdate` describes a call by the array it observes on entry, its
resulting array and a frame for one absolute cell. A conditional write may
leave the heap unchanged. The summary describes the endpoints in either case
without specifying which instructions ran.
-/

namespace Complexity.Language

/-- Compose frames through the actual intermediate heap, allowing changes
in the union of the two footprints. They may overlap. -/
theorem Heap.PreservesOutside.trans_union {left right : Set (Nat × Nat)}
    {initial middle finish : Heap} (first : Heap.PreservesOutside left initial middle)
    (second : Heap.PreservesOutside right middle finish) :
    Heap.PreservesOutside (left ∪ right) initial finish :=
  (first.mono Set.subset_union_left).trans (second.mono Set.subset_union_right)

namespace Buffer

/-- An in-bounds update with a single possible destination in the shared heap.
The array and its index refer to the view, while the frame uses the absolute cell. -/
structure CellUpdate {τ : CellTy} (xs : Buffer τ) (initial finish : Heap)
    (values : Array (CellValue τ)) (i : Nat) (hi : i < values.size) (new : CellValue τ) :
    Prop where
  /-- The original array belongs to this view at the call's entry. -/
  before : xs.Contents initial values
  /-- The same view observes the updated array on return. -/
  contents : xs.Contents finish (values.set i new hi)
  /-- All other absolute cells retain their read outcomes. -/
  frame : Heap.PreservesOutside {(xs.object, xs.offset + i)} initial finish

namespace CellUpdate

variable {τ σ : CellTy} {xs : Buffer τ} {initial finish : Heap}
    {values : Array (CellValue τ)} {i : Nat} {hi : i < values.size} {new : CellValue τ}

/-- The actual successful write supplies the bound for the array update. -/
theorem of_write (observed : xs.Contents initial values)
    (written : initial.write xs i new = .ok finish) :
    xs.CellUpdate initial finish values i (observed.index_lt_size_of_write written) new :=
  ⟨observed, observed.write written, Heap.PreservesOutside.write_singleton written⟩

/-- Skipping a write retains the old element and the very same heap. -/
theorem unchanged (observed : xs.Contents initial values) (hi : i < values.size) :
    xs.CellUpdate initial initial values i hi values[i] :=
  ⟨observed, by simpa using observed, Heap.PreservesOutside.refl _ _⟩

variable (update : xs.CellUpdate initial finish values i hi new)

include update

/-- The updated position is a legal index of the borrowed view. -/
theorem index_lt_length : i < xs.length := by
  simpa only [update.before.size_eq] using hi

/-- Read back the advertised value at the actual final heap. -/
theorem read : finish.read xs i = .ok new := by
  simpa only [Array.getElem_set_self] using
    update.contents.read (index := i) (by simpa only [Array.size_set] using hi)

/-- Every other position keeps its read outcome, including a failed read. -/
theorem read_eq_of_ne {j : Nat} (different : j ≠ i) :
    finish.read xs j = initial.read xs j :=
  update.frame.read_eq xs j (by simp [different])

/-- An in-bounds read away from the destination returns the original element. -/
theorem read_of_ne {j : Nat} (hj : j < values.size) (different : j ≠ i) :
    finish.read xs j = .ok values[j] :=
  (update.read_eq_of_ne different).trans (update.before.read hj)

/-- Forget the location within the writer when a whole-view frame suffices. -/
theorem preservesOutside : xs.PreservesOutside initial finish := by
  intro σ other otherValues separated observed
  apply update.frame.contents observed
  intro j hj same
  exact separated.location_ne update.index_lt_length hj (Set.mem_singleton_iff.mp same).symm

variable {other : Buffer σ} {otherValues : Array (CellValue σ)}

/-- Transport a disjoint reader through the call. -/
theorem contents_of_disjoint (separated : xs.Disjoint other)
    (observed : other.Contents initial otherValues) : other.Contents finish otherValues :=
  update.preservesOutside other otherValues separated observed

/-- Even overlapping views keep their contents when the one possible
destination misses the reader's half-open interval. -/
theorem contents_of_miss (miss : xs.object ≠ other.object ∨ xs.offset + i < other.offset ∨
    other.offset + other.length ≤ xs.offset + i) (observed : other.Contents initial otherValues) :
    other.Contents finish otherValues := by
  apply update.frame.contents observed
  intro j hj
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  omega

end CellUpdate

end Buffer

end Complexity.Language
