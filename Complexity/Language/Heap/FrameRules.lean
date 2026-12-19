/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame
import Complexity.Language.Heap.Prefix

/-!
# Logical frame rules for borrowed views

A write has a single absolute destination. Even overlapping views can retain
their contents when that cell lies outside the observed interval. Allocation
preserves every old observation by exact object prefix. The stronger
`Heap.PreservesOutside` also constrains failed reads at previously absent
objects, so an allocation does not in general give that stronger frame.
-/

namespace Complexity.Language

namespace Heap

/-- Bounds and object counts available to arithmetic from a successful write. -/
theorem write_bounds {heap finish : Heap} {τ : CellTy} {buffer : Buffer τ}
    {index : Nat} {value : CellValue τ}
    (written : heap.write buffer index value = .ok finish) :
    index < buffer.length ∧ buffer.object < heap.objects.size ∧
      finish.objects.size = heap.objects.size := by
  obtain ⟨_, found, _, bound, rfl⟩ := write_eq_ok_iff.mp written
  exact ⟨bound, object_lt_size found, by simp [replace]⟩

/-- Use a named result from the allocation contract as an exact prefix step. -/
theorem prefix_of_alloc {heap finish : Heap} {τ : CellTy} {fresh : Buffer τ}
    {length : Nat} {value : CellValue τ}
    (allocated : heap.alloc length value = (fresh, finish)) :
    List.IsPrefix heap.objects.toList finish.objects.toList := by
  simpa only [allocated] using heap.objects_prefix_alloc length value

/-- Recover the initial array when the contract names both allocation results. -/
theorem contents_of_alloc {heap finish : Heap} {τ : CellTy} {fresh : Buffer τ}
    {length : Nat} {value : CellValue τ}
    (allocated : heap.alloc length value = (fresh, finish)) :
    fresh.Contents finish (Array.replicate length value) := by
  simpa only [allocated] using heap.alloc_contents length value

/-- The descriptor and object count returned by a successful allocation. -/
theorem alloc_bounds {heap finish : Heap} {τ : CellTy} {fresh : Buffer τ}
    {length : Nat} {value : CellValue τ}
    (allocated : heap.alloc length value = (fresh, finish)) :
    fresh.object = heap.objects.size ∧ fresh.offset = 0 ∧ fresh.length = length ∧
      finish.objects.size = heap.objects.size + 1 := by
  unfold alloc at allocated
  cases allocated
  exact ⟨rfl, rfl, rfl, by simp⟩

end Heap

namespace Buffer

/-- Successful slicing determines the absolute interval, even when the
result is named separately from the parent. -/
theorem slice_bounds {τ : CellTy} {parent view : Buffer τ} {start count : Nat}
    (sliced : parent.slice start count = .ok view) :
    view.object = parent.object ∧ view.offset = parent.offset + start ∧
      view.length = count ∧ start + count ≤ parent.length := by
  unfold slice at sliced
  split at sliced
  · cases sliced
    exact ⟨rfl, rfl, rfl, by assumption⟩
  · contradiction

/-- Keep a view when just the actual write misses it. The writer's remaining
cells may overlap the observed view. -/
theorem Contents.write_of_miss {τ σ : CellTy} {writer : Buffer τ} {view : Buffer σ}
    {heap finish : Heap} {values : Array (CellValue σ)} {index : Nat} {value : CellValue τ}
    (observed : view.Contents heap values)
    (written : heap.write writer index value = .ok finish)
    (miss : writer.object ≠ view.object ∨ writer.offset + index < view.offset ∨
      view.offset + view.length ≤ writer.offset + index) :
    view.Contents finish values := by
  apply (Heap.PreservesOutside.write_singleton written).contents observed
  intro i bound
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- Exact object prefixes preserve all previously observed views. -/
theorem PreservesOutside.of_prefix {τ : CellTy} {buffer : Buffer τ} {initial finish : Heap}
    (extension : List.IsPrefix initial.objects.toList finish.objects.toList) :
    buffer.PreservesOutside initial finish := by
  intro σ other values _ observed
  exact observed.mono_prefix extension

/-- A write through any alias is permitted if its destination belongs to
the advertised region. The writer's entire interval need not be included. -/
theorem PreservesOutside.write_cell {τ σ : CellTy} {writer : Buffer τ} {region : Buffer σ}
    {heap finish : Heap} {index : Nat} {value : CellValue τ}
    (written : heap.write writer index value = .ok finish)
    (inside : writer.object = region.object ∧ region.offset ≤ writer.offset + index ∧
      writer.offset + index < region.offset + region.length) :
    region.PreservesOutside heap finish := by
  intro κ other values separated observed
  apply (Heap.PreservesOutside.write_singleton written).contents observed
  intro i bound same
  have different := separated.location_ne
    (index := writer.offset + index - region.offset) (by omega) bound
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at same
  apply different
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end Buffer

end Complexity.Language
