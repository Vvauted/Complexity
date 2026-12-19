/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Math.Operations
import Mathlib.Tactic.Tauto

/-! # Local losses and the two boundary paths -/

namespace Complexity.Examples.SegmentBeats
open Finset

variable {x : Nat → Nat} {l h lo hi : Nat} {u : Cut}

/-- Every logical interval contributes, including lazy descendants. -/
def potential (x : Nat → Nat) (l : Nat) : Nat → Nat
  | 0 => (vals x l 0).card
  | h+1 => (vals x l (h+1)).card + potential x l h + potential x (l+2^h) h

theorem potential_le (x : Nat → Nat) (l h : Nat) :
    potential x l h ≤ 2^h * (h+1) := by
  have size : (vals x l h).card ≤ 2^h :=
    card_image_le.trans (by simp [cells])
  induction h generalizing l with
  | zero => simpa [potential] using size
  | succ h ih =>
    have a := ih l (card_image_le.trans (by simp [cells]))
    have b := ih (l+2^h) (card_image_le.trans (by simp [cells]))
    rw [potential]
    calc
      _ ≤ 2^(h+1) + 2^h * (h+1) + 2^h * (h+1) :=
        Nat.add_le_add (Nat.add_le_add size a) b
      _ = _ := by ring

theorem gain_le_one (x : Nat → Nat) (l h : Nat) (u : Cut) :
    (vals (u.apply x) l h).card ≤ (vals x l h).card + 1 := by
  apply le_trans _ (card_insert_le u.cap (vals x l h))
  apply card_le_card
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  have mem : x i ∈ vals x l h := mem_image_of_mem _ hi
  unfold Cut.apply
  split
  · rcases le_total (x i) u.cap with le | ge
    · rw [min_eq_left le]; exact mem_insert_of_mem mem
    · rw [min_eq_right ge]; exact mem_insert_self _ _
  · exact mem_insert_of_mem mem

theorem full_image (hf : full l h u.lo u.hi) :
    vals (u.apply x) l h = (vals x l h).image (fun v => min v u.cap) := by
  unfold vals
  rw [image_image]
  exact image_congr fun _ hi => if_pos (covered hf hi)

theorem full_drop (hf : full l h u.lo u.hi) (pos : 0 < u.cap)
    (hard : u.cap ≤ (stats x l h).second) :
    (vals (u.apply x) l h).card + 1 ≤ (vals x l h).card := by
  let m := (stats x l h).top
  obtain ⟨i, hi, eq⟩ := exists_mem_eq_sup _ (nonempty_cells l h)
    (fun k => if x k < m then x k else 0)
  change u.cap ≤ (cells l h).sup (fun k => if x k < m then x k else 0) at hard
  rw [eq] at hard
  split at hard
  · rename_i lt
    have mem : x i ∈ vals x l h := mem_image_of_mem _ hi
    have hm : m ∈ vals x l h := by
      obtain ⟨j, hj, e⟩ := top_mem x l h
      exact mem_image.mpr ⟨j, hj, e.symm⟩
    rw [full_image hf]
    have sub : (vals x l h).image (fun v => min v u.cap) ⊆
        ((vals x l h).erase m).image (fun v => min v u.cap) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      by_cases e : w = m
      · exact mem_image.mpr ⟨x i, mem_erase.mpr ⟨lt.ne, mem⟩, by
          rw [e, min_eq_right hard, min_eq_right (hard.trans lt.le)]⟩
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨e, hw⟩)
    exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) (card_erase_lt_of_mem hm)
  · omega

/-- Endpoints strictly inside this interval can cause partial descent. -/
def inside (l h k : Nat) : Nat := if l < k ∧ k < l+2^h then 1 else 0

def edges (l h lo hi : Nat) := inside l h lo + inside l h hi

theorem edges_le (l h lo hi : Nat) : edges l h lo hi ≤ 2 := by
  unfold edges inside
  split_ifs <;> omega

theorem edges_split (l h lo hi : Nat) :
    edges l h lo hi + edges (l+2^h) h lo hi ≤ edges l (h+1) lo hi := by
  have one (k : Nat) : inside l h k + inside (l+2^h) h k ≤ inside l (h+1) k := by
    simp only [inside, pow_succ]
    split_ifs <;> omega
  unfold edges
  have a := one lo
  have b := one hi
  omega

theorem partial_edge (hit : ¬miss l h lo hi) (partial' : ¬full l h lo hi) :
    1 ≤ edges l h lo hi := by
  unfold miss at hit
  unfold full at partial'
  unfold edges inside
  split_ifs <;> omega

theorem gain (x : Nat → Nat) (l h : Nat) (u : Cut) :
    (vals (u.apply x) l h).card ≤ (vals x l h).card + edges l h u.lo u.hi := by
  by_cases hm : miss l h u.lo u.hi
  · have e : vals (u.apply x) l h = vals x l h :=
      image_congr fun _ hi => if_neg (outside hm hi)
    rw [e]; omega
  by_cases hf : full l h u.lo u.hi
  · rw [full_image hf]
    exact card_image_le.trans (Nat.le_add_right _ _)
  exact (gain_le_one x l h u).trans (Nat.add_le_add_left (partial_edge hm hf) _)

theorem edge_budget (l h lo hi : Nat) :
    4 * h * edges l h lo hi + 4 * h * edges (l+2^h) h lo hi +
      4 * edges l (h+1) lo hi ≤ 4 * (h+1) * edges l (h+1) lo hi := by
  rw [← Nat.left_distrib, Nat.left_distrib 4 h 1, Nat.right_distrib]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (edges_split _ _ _ _)) (by simp)

theorem visits_pos (x : Nat → Nat) (l h : Nat) (u : Cut) :
    1 ≤ (update x l h u).2 := by
  cases h <;> rw [update] <;> (try dsimp only) <;> split_ifs <;> simp
  omega

theorem query_bound (x : Nat → Nat) (l h lo hi : Nat) :
    (query x l h lo hi).2 ≤ 1 + 4 * h * edges l h lo hi := by
  induction h generalizing l with
  | zero =>
    rw [query]
    split_ifs <;> simp
  | succ h ih =>
    rw [query]
    split
    · simp
    rename_i hit
    split
    · simp
    rename_i hf
    have a := ih l
    have b := ih (l+2^h)
    have pay := edge_budget l h lo hi
    have boundary : 1 ≤ edges l (h+1) lo hi := partial_edge hit hf
    (try dsimp only)
    omega

theorem update_bound (x : Nat → Nat) (l h : Nat) (u : Cut) (pos : 0 < u.cap) :
    (update x l h u).2 + 2 * potential (u.apply x) l h ≤
      1 + 2 * potential x l h + 4 * h * edges l h u.lo u.hi := by
  induction h generalizing l with
  | zero =>
    have e : edges l 0 u.lo u.hi = 0 := by
      simp only [edges, inside, pow_zero]
      split_ifs <;> omega
    have g := gain x l 0 u
    rw [update, potential, potential]
    split_ifs <;> (try dsimp only) <;> omega
  | succ h ih =>
    have a := ih l
    have b := ih (l+2^h)
    have pay := edge_budget l h u.lo u.hi
    have g := gain x l (h+1) u
    rw [potential, potential]
    by_cases stop : miss l (h+1) u.lo u.hi ∨ (stats x l (h+1)).top ≤ u.cap ∨
        (full l (h+1) u.lo u.hi ∧ (stats x l (h+1)).second < u.cap)
    · have one : (update x l (h+1) u).2 = 1 := by
        rw [update]
        (try dsimp only)
        split
        · rfl
        · rename_i active
          rw [if_pos (show full l (h+1) u.lo u.hi ∧ (stats x l (h+1)).second < u.cap by tauto)]
      have left : 1 ≤ (update x l h u).2 := visits_pos x l h u
      have right := visits_pos x (l+2^h) h u
      omega
    rw [update]
    (try dsimp only)
    rw [if_neg (show ¬ (miss l (h+1) u.lo u.hi ∨ (stats x l (h+1)).top ≤ u.cap) by tauto),
      if_neg (show ¬ (full l (h+1) u.lo u.hi ∧ (stats x l (h+1)).second < u.cap) by tauto)]
    (try dsimp only)
    by_cases hf : full l (h+1) u.lo u.hi
    · have drop := full_drop (x := x) hf pos (le_of_not_gt (by tauto))
      omega
    · have boundary := partial_edge (show ¬miss l (h+1) u.lo u.hi by tauto) hf
      omega
end Complexity.Examples.SegmentBeats
