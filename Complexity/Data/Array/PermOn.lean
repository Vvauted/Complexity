/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Init.Data.Array.Perm

/-!
# Permutations within an array interval

A whole-array permutation with a fixed prefix and suffix composes directly.
Cancelling the two unchanged parts recovers the permutation of the slice.
-/

namespace Array

variable {α : Type u}

/-- Only the elements in the half-open interval `[lo, hi)` may be permuted.
The endpoints use the same truncation conventions as `Array.extract`. -/
def PermOn (a b : Array α) (lo hi : Nat) : Prop :=
  List.Perm a.toList b.toList ∧
  b.toList.take lo = a.toList.take lo ∧ b.toList.drop hi = a.toList.drop hi

namespace PermOn

variable {a b c : Array α} {lo hi : Nat}

theorem refl (a : Array α) (lo hi : Nat) : PermOn a a lo hi :=
  ⟨.refl _, rfl, rfl⟩

theorem whole (h : PermOn a b lo hi) : List.Perm a.toList b.toList := h.1

theorem take (h : PermOn a b lo hi) : b.toList.take lo = a.toList.take lo := h.2.1

theorem drop (h : PermOn a b lo hi) : b.toList.drop hi = a.toList.drop hi := h.2.2

theorem size (h : PermOn a b lo hi) : b.size = a.size := by
  simpa using h.whole.length_eq.symm

theorem trans (h : PermOn a b lo hi) (k : PermOn b c lo hi) : PermOn a c lo hi :=
  ⟨h.whole.trans k.whole, k.take.trans h.take, k.drop.trans h.drop⟩

/-- A change confined to a subinterval is also confined to its parent. -/
theorem widen (h : PermOn a b lo hi) {l r : Nat} (hl : l ≤ lo) (hr : hi ≤ r) :
    PermOn a b l r := by
  refine ⟨h.whole, ?_, ?_⟩
  · simpa only [List.take_take, Nat.min_eq_left hl] using congrArg (List.take l) h.take
  · simpa only [List.drop_drop, Nat.add_sub_of_le hr] using congrArg (List.drop (r - hi)) h.drop

private theorem whole_iff_extract (ht : b.toList.take lo = a.toList.take lo)
    (hd : b.toList.drop hi = a.toList.drop hi) :
    List.Perm a.toList b.toList ↔
      List.Perm (a.extract lo hi).toList (b.extract lo hi).toList := by
  -- The suffix starts at max lo hi so a reversed interval counts no entries twice.
  have split (xs : Array α) :
      xs.toList.take lo ++ ((xs.extract lo hi).toList ++
        (xs.toList.drop hi).drop (lo - hi)) = xs.toList := by
    rw [Array.toList_extract, List.extract_eq_drop_take, List.drop_drop,
      show hi + (lo - hi) = lo + (hi - lo) by omega, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  symm
  rw [← List.perm_append_right_iff ((a.toList.drop hi).drop (lo - hi)),
    ← List.perm_append_left_iff (a.toList.take lo), split a, ← ht, ← hd, split b]

/-- Cancel the unchanged prefix and suffix, including when the slice is empty. -/
theorem extract (h : PermOn a b lo hi) :
    List.Perm (a.extract lo hi).toList (b.extract lo hi).toList :=
  (whole_iff_extract h.take h.drop).mp h.whole

theorem of_extract (ht : b.toList.take lo = a.toList.take lo)
    (hd : b.toList.drop hi = a.toList.drop hi)
    (hp : List.Perm (a.extract lo hi).toList (b.extract lo hi).toList) :
    PermOn a b lo hi :=
  ⟨(whole_iff_extract ht hd).mpr hp, ht, hd⟩

/-- Exchange two valid positions in the interval. They may coincide. -/
theorem swap {i j : Nat} (hi' : i < a.size) (hj' : j < a.size)
    (li : lo ≤ i) (iu : i < hi) (lj : lo ≤ j) (ju : j < hi) :
    PermOn a (a.swap i j hi' hj') lo hi := by
  refine ⟨(Array.swap_perm hi' hj').toList.symm, ?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro k hk _
    simp only [List.length_take] at hk
    rw [List.getElem_take, List.getElem_take, Array.getElem_toList, Array.getElem_toList,
      Array.getElem_swap, if_neg (by omega), if_neg (by omega)]
  · apply List.ext_getElem (by simp)
    intro k _ _
    rw [List.getElem_drop, List.getElem_drop, Array.getElem_toList, Array.getElem_toList,
      Array.getElem_swap, if_neg (by omega), if_neg (by omega)]

/-- Transport a uniform property of all entries, such as a value bound. -/
theorem preserves (h : PermOn a b lo hi) {P : α → Prop}
    (initial : ∀ i (hi : i < a.size), P a[i]) : ∀ i (hi : i < b.size), P b[i] := by
  intro i hi
  have mem : b[i] ∈ a.toList := h.whole.mem_iff.mpr (by simp)
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
  rw [← eq, Array.getElem_toList]
  exact initial j _

end PermOn
end Array
