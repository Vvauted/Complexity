/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Change

/-!
# What survives an in-place exchange?

A caller wants to reuse the capacity check for a slice and keep reading a
neighbor. Choose `Buffer.Contents` for the representation and `Array.size` for
the observation. The footprint starts at the slice offset, so another slice
of the same object can lie outside it. Capacity here is an exclusive limit on
the end of the slice in that object.

Prove the effect at each write. Keep the successful write equation alongside
the summary. A summary alone gives neither execution nor a resource bound.
-/

namespace ComplexityDocs.Verification.HeapChange

open Complexity.Language

variable {xs ys : Buffer .nat} {initial : Heap} {a : Array Nat}

/-- Absolute cells of the first n entries of the view. -/
def cells (xs : Buffer .nat) (n : Nat) : Set (Nat × Nat) :=
  {p | ∃ i < n, (xs.object, xs.offset + i) = p}

/-- Store one value and expose both the actual heap step and its effect. -/
theorem store (seen : xs.Contents initial a) {i : Nat} (hi : i < a.size) (x : Nat) :
    ∃ last, initial.write xs i x = .ok last ∧
      Heap.Change xs.Contents Array.size (cells xs) initial a last (a.set i x hi) := by
  obtain ⟨last, written, observed⟩ := seen.write_exists hi x
  exact ⟨last, written, observed, Array.size_set hi, .write written ⟨i, hi, rfl⟩⟩

/-!
Use `first.represented` at the next store and `first.preserve` for its index.
The second value comes from the original array. This works even when the
indices coincide. Both the heap and array at the join must match for
`first.trans second`. Its frame uses the original size, so the caller can
apply the original capacity check with `both.preserve`.
-/

/-- Exchange two entries within a reserved slice. -/
theorem exchange (seen : xs.Contents initial a) (i j : Nat)
    (hi : i < a.size) (hj : j < a.size)
    {capacity : Nat} (fits : xs.offset + a.size ≤ capacity) :
    let tmp := a.set i a[j] hi
    let result := tmp.set j a[i] (by simpa [tmp] using hj)
    ∃ mid last, initial.write xs i a[j] = .ok mid ∧ mid.write xs j a[i] = .ok last ∧
      xs.Contents last result ∧ result.size = a.size ∧
      Heap.PreservesOutside (cells xs a.size) initial last ∧
      xs.offset + result.size ≤ capacity := by
  intro tmp result
  obtain ⟨mid, written, first⟩ := store seen hi a[j]
  obtain ⟨last, saved, second⟩ := store first.represented (first.preserve (j < ·) hj) a[i]
  have both := first.trans second
  exact ⟨mid, last, written, saved, both.represented, both.same, both.frame,
    both.preserve (fun n => xs.offset + n ≤ capacity) fits⟩

/-!
## Which contents survive?

For a disjoint slice, exclude each absolute cell from the frame. For the
destination itself, use the updated representation to read the new value.
A size equality cannot justify reusing the old contents there.
-/

/-- The neighbor survives even if the exchange changes the value at the second index. -/
theorem exchange_disjoint (seen : xs.Contents initial a) (i j : Nat)
    (hi : i < a.size) (hj : j < a.size) (different : a[i] ≠ a[j])
    {capacity : Nat} (fits : xs.offset + a.size ≤ capacity)
    {b : Array Nat} (neighbor : ys.Contents initial b) (apart : xs.Disjoint ys) :
    ∃ mid last, initial.write xs i a[j] = .ok mid ∧ mid.write xs j a[i] = .ok last ∧
      ys.Contents last b ∧ last.read xs j ≠ initial.read xs j := by
  obtain ⟨mid, last, first, second, observed, size, frame, _⟩ := exchange seen i j hi hj fits
  refine ⟨mid, last, first, second, frame.contents neighbor ?_, ?_⟩
  · rintro k hk ⟨l, hl, same⟩
    exact apart.location_ne (by simpa only [seen.size_eq] using hl : l < xs.length) hk same
  · rw [observed.read (index := j) (by rwa [size]), seen.read hj, Array.getElem_set_self]
    exact fun eq => different (Except.ok.inj eq)

end ComplexityDocs.Verification.HeapChange
