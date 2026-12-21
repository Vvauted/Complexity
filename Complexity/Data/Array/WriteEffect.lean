/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Init.Data.Array.Lemmas

/-!
# Pointwise effects of successive array writes

A write effect describes the value at each valid address as a function of
its previous value. Composition follows the intermediate array, including
when a later write replaces an earlier one at the same address.
-/

namespace Array

variable {α : Type u}

/-- The array keeps its size and each in-bounds read observes the given update.
The update can capture values read from the array before the writes. -/
structure WriteEffect (a b : Array α) (update : Nat → α → α) : Prop where
  size : b.size = a.size
  read : ∀ i, i < a.size → ∀ d, b.getD i d = update i (a.getD i d)

namespace WriteEffect

variable {a b c : Array α} {u v : Nat → α → α}

/-- Compose at the actual intermediate array, with the last write taking priority. -/
theorem trans (first : WriteEffect a b u) (second : WriteEffect b c v) :
    WriteEffect a c (fun i x => v i (u i x)) := by
  refine ⟨second.size.trans first.size, fun i hi d => ?_⟩
  rw [second.read i (first.size.symm ▸ hi) d, first.read i hi d]

/-- At a fixed point of the update the old observation survives. Out-of-bounds
lookups on both sides return the same default. -/
theorem frame (effect : WriteEffect a b u) {i : Nat} (fixed : ∀ x, u i x = x) (d : α) :
    b.getD i d = a.getD i d := by
  by_cases hi : i < a.size
  · rw [effect.read i hi, fixed]
  · simp [Array.getD, effect.size, hi]

/-- Transport an indexed representation predicate through a whole update. -/
theorem preserves (effect : WriteEffect a b u) {P : Nat → α → Prop}
    (initial : ∀ i (hi : i < a.size), P i a[i])
    (step : ∀ i, i < a.size → ∀ x, P i x → P i (u i x)) :
    ∀ i (hi : i < b.size), P i b[i] := by
  intro i hi
  have old : i < a.size := effect.size ▸ hi
  have eq := effect.read i old a[i]
  simp only [Array.getD, dif_pos hi, dif_pos old] at eq
  change b[i] = u i a[i] at eq
  rw [eq]
  exact step i old _ (initial i old)

/-- A single guarded write. A hit requires the read bound in `read`. -/
theorem single (a : Array α) (j : Nat) (y : α) :
    WriteEffect a (a.setIfInBounds j y) (fun i x => if i = j then y else x) := by
  refine ⟨Array.size_setIfInBounds .., fun i hi d => ?_⟩
  simp only [Array.getD, Array.size_setIfInBounds, dif_pos hi]
  change (a.setIfInBounds j y)[i]'(by simpa using hi) = _
  rw [Array.getElem_setIfInBounds]
  · simp only [eq_comm]
    rfl

/-- Extend an effect by a write to the resulting array. -/
theorem thenSet (effect : WriteEffect a b u) (j : Nat) (y : α) :
    WriteEffect a (b.setIfInBounds j y) (fun i x => if i = j then y else u i x) :=
  effect.trans (single b j y)

/-- Updating a list of addresses with a common value depends only on
membership in the image. Repeated keys and aliases are allowed. -/
theorem scatter {ι : Type v} (a : Array α) (addr : ι → Nat) (keys : List ι) (y : α) :
    WriteEffect a (keys.foldl (fun t s => t.setIfInBounds (addr s) y) a)
      (fun i x => if i ∈ keys.map addr then y else x) := by
  induction keys generalizing a with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons s ss ih =>
    have both := (single a (addr s) y).trans (ih _)
    refine ⟨both.size, fun i hi d => ?_⟩
    rw [List.foldl_cons, both.read i hi d, List.map_cons]
    by_cases hit : i ∈ ss.map addr <;> simp [hit]

end WriteEffect
end Array
