/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame

/-!
# Transporting successful reads through heap frames

Use a cell footprint for a precise mutation contract or a borrowed region for
a call that can also allocate. Both interfaces keep the original read handle.
-/

namespace Complexity.Language

variable {initial finish : Heap} {τ σ : CellTy} {view : Buffer σ}
  {index : Nat} {value : CellValue σ}

/-- Transport a successful read past a call allowed to change one absolute cell. -/
theorem Heap.PreservesOutside.read_of_ne {cell : Nat × Nat}
    (frame : Heap.PreservesOutside {cell} initial finish)
    (observed : initial.read view index = .ok value)
    (different : cell ≠ (view.object, view.offset + index)) :
    finish.read view index = .ok value :=
  (frame.read_eq view index (fun h => different (Set.mem_singleton_iff.mp h).symm)).trans observed

namespace Buffer.PreservesOutside

variable {region : Buffer τ}

/-- Even an overlapping view remains valid. Its empty end slice is disjoint
from every region and witnesses the required extent in the final heap. -/
theorem valid (frame : region.PreservesOutside initial finish) (before : view.Valid initial) :
    view.Valid finish := by
  let endpoint : Buffer σ := ⟨view.object, view.offset + view.length, 0⟩
  have fits : endpoint.Valid initial := before.slice (offset := view.length) (length := 0) (by simp)
  obtain ⟨_, contents⟩ := fits.contents
  have separated : region.Disjoint endpoint := Or.inr (by simp [endpoint])
  obtain ⟨values, found, extent⟩ := (frame.contents separated contents).valid
  exact ⟨values, found, extent⟩

/-- Only the observed cell must miss the region. The rest of the view may overlap. -/
theorem read_of_miss (frame : region.PreservesOutside initial finish)
    (observed : initial.read view index = .ok value)
    (miss : region.object ≠ view.object ∨ view.offset + index < region.offset ∨
      region.offset + region.length ≤ view.offset + index) :
    finish.read view index = .ok value := by
  obtain ⟨values, found, extent, bound, atIndex⟩ := Heap.read_eq_ok_iff.mp observed
  let cell : Buffer σ := ⟨view.object, view.offset + index, 1⟩
  have separated : region.Disjoint cell := by
    rcases miss with different | outside
    · exact Or.inl different
    right
    apply Set.disjoint_left.mpr
    intro i hi hj
    change region.offset ≤ i ∧ i < region.offset + region.length at hi
    change view.offset + index ≤ i ∧ i < view.offset + index + 1 at hj
    omega
  have before : view.Valid initial := ⟨values, found, extent⟩
  have fits : cell.Valid initial := before.slice (offset := index) (length := 1) (by omega)
  obtain ⟨xs, contents⟩ := fits.contents
  have zero : 0 < xs.size := by rw [contents.size_eq]; exact Nat.zero_lt_one
  have old := contents.read zero
  have new := (frame.contents separated contents).read zero
  obtain ⟨after, lookup, size⟩ := frame.valid before
  have oldEq : initial.read cell 0 = .ok value :=
    Heap.read_eq_ok_iff.mpr ⟨values, found, by dsimp [cell]; omega, Nat.zero_lt_one, atIndex⟩
  have newEq := new.trans (old.symm.trans oldEq)
  rw [Heap.read_eq (buffer := cell) lookup (by dsimp [cell]; omega) Nat.zero_lt_one] at newEq
  exact Heap.read_eq_ok_iff.mpr ⟨after, lookup, size, bound, Except.ok.inj newEq⟩

/-- Transport a read through a borrowed frame using whole-view separation. -/
theorem read (frame : region.PreservesOutside initial finish)
    (separated : region.Disjoint view) (observed : initial.read view index = .ok value) :
    finish.read view index = .ok value := by
  apply frame.read_of_miss observed
  obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp observed
  rcases separated with different | intervals
  · exact Or.inl different
  right
  have outside : view.offset + index ∉ Set.Ico region.offset (region.offset + region.length) :=
    fun inside => Set.disjoint_left.mp intervals inside ⟨by omega, by omega⟩
  simp only [Set.mem_Ico] at outside
  omega

end Buffer.PreservesOutside

end Complexity.Language
