/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame
import Mathlib.Data.Set.Lattice

/-!
# Cell frames over a finite sequence of heaps

The step at index `i` relates `heap i` to `heap (i + 1)`. Only steps before
`n` need a frame. Their allowed regions may overlap and may depend on the
intermediate heaps. A reader can share an object with the writers as long
as every allowed region misses its cells.
-/

namespace Complexity.Language.Heap

/-- A fixed frame composes along any finite prefix, including zero steps. -/
theorem PreservesOutside.prefix_const (heap : Nat → Heap) {allowed : Set (Nat × Nat)}
    {n : Nat} (step : ∀ i, i < n → PreservesOutside allowed (heap i) (heap (i + 1))) :
    PreservesOutside allowed (heap 0) (heap n) := by
  induction n with
  | zero => exact PreservesOutside.refl _ _
  | succ n ih =>
    exact (ih fun i hi => step i (Nat.lt_succ_of_lt hi)).trans (step n (Nat.lt_succ_self n))

/-- Outside the union of the first `n` permitted regions, every read has
its original outcome, including failures. The union is empty for `n = 0`. -/
theorem PreservesOutside.prefix (heap : Nat → Heap) (allowed : Nat → Set (Nat × Nat))
    {n : Nat} (step : ∀ i, i < n → PreservesOutside (allowed i) (heap i) (heap (i + 1))) :
    PreservesOutside (⋃ i < n, allowed i) (heap 0) (heap n) :=
  PreservesOutside.prefix_const heap fun i hi =>
    (step i hi).mono fun _ member => Set.mem_iUnion₂.mpr ⟨i, hi, member⟩

/-- Transport a view's contents along the prefix by checking separation
one step at a time, using absolute cells even for slices of the same object. -/
theorem PreservesOutside.contents_prefix (heap : Nat → Heap) (allowed : Nat → Set (Nat × Nat))
    {n : Nat} (step : ∀ i, i < n → PreservesOutside (allowed i) (heap i) (heap (i + 1)))
    {τ : CellTy} {view : Buffer τ} {values : Array (CellValue τ)}
    (observed : view.Contents (heap 0) values)
    (miss : ∀ i, i < n → ∀ j, j < view.length →
      (view.object, view.offset + j) ∉ allowed i) :
    view.Contents (heap n) values := by
  apply (PreservesOutside.prefix heap allowed step).contents observed
  intro j hj member
  obtain ⟨i, hi, hit⟩ := Set.mem_iUnion₂.mp member
  exact miss i hi j hj hit

end Complexity.Language.Heap
