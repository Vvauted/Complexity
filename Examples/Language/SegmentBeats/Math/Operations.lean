/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Math.Base

/-! # Counted range chmin and range sum on a perfect tree -/

namespace Complexity.Examples.SegmentBeats
open Finset

def miss (l h lo hi : Nat) := hi ≤ l ∨ l + 2^h ≤ lo
def full (l h lo hi : Nat) := lo ≤ l ∧ l + 2^h ≤ hi
instance (l h lo hi : Nat) : Decidable (miss l h lo hi) := by unfold miss; infer_instance
instance (l h lo hi : Nat) : Decidable (full l h lo hi) := by unfold full; infer_instance

/-- Fallback at a leaf is unreachable for positive caps. -/
def update (x : Nat → Nat) (l h : Nat) (u : Cut) : Stats × Nat :=
  let a := stats x l h
  if miss l h u.lo u.hi ∨ a.top ≤ u.cap then (a, 1)
  else if full l h u.lo u.hi ∧ a.second < u.cap then (a.lower u.cap, 1)
  else match h with
    | 0 => (a, 1)
    | k+1 =>
      let p := update x l k u
      let q := update x (l+2^k) k u
      (p.1.merge q.1, 1 + p.2 + q.2)

def query (x : Nat → Nat) (l h lo hi : Nat) : Nat × Nat :=
  if miss l h lo hi then (0, 1)
  else if full l h lo hi then ((stats x l h).total, 1)
  else match h with
    | 0 => (0, 1)
    | k+1 =>
      let p := query x l k lo hi
      let q := query x (l+2^k) k lo hi
      (p.1 + q.1, 1 + p.2 + q.2)

variable {x : Nat → Nat} {l h i lo hi : Nat} {u : Cut}

theorem covered (hf : full l h lo hi) (hi' : i ∈ cells l h) : lo ≤ i ∧ i < hi := by
  unfold full at hf
  simp only [cells, mem_Ico] at hi'
  omega

theorem outside (hm : miss l h lo hi) (hi' : i ∈ cells l h) : ¬(lo ≤ i ∧ i < hi) := by
  unfold miss at hm
  simp only [cells, mem_Ico] at hi'
  omega

theorem leaf_full (hm : ¬miss l 0 lo hi) : full l 0 lo hi := by
  simp only [miss, pow_zero] at hm
  simp only [full, pow_zero]
  omega

theorem leaf_second (x : Nat → Nat) (l : Nat) : (stats x l 0).second = 0 := by
  simp [stats, summary, cells]

theorem query_correct (x : Nat → Nat) (l h lo hi : Nat) :
    (query x l h lo hi).1 = ∑ i ∈ cells l h, if lo ≤ i ∧ i < hi then x i else 0 := by
  induction h generalizing l with
  | zero =>
    rw [query]
    split
    · rename_i hm
      exact (sum_eq_zero fun i hi' => if_neg (outside hm hi')).symm
    · rename_i hm
      rw [if_pos (leaf_full hm)]
      exact sum_congr rfl fun i hi' => (if_pos (covered (leaf_full hm) hi')).symm
  | succ h ih =>
    rw [query]
    split
    · rename_i hm
      exact (sum_eq_zero fun i hi' => if_neg (outside hm hi')).symm
    split
    · rename_i hf
      exact sum_congr rfl fun i hi' => (if_pos (covered hf hi')).symm
    dsimp only
    rw [ih, ih, split_cells, sum_union (apart l h)]

theorem lower_correct (hf : full l h u.lo u.hi)
    (lt : u.cap < (stats x l h).top) (gap : (stats x l h).second < u.cap) :
    (stats x l h).lower u.cap = stats (u.apply x) l h := by
  let m := (stats x l h).top
  let s := cells l h
  have atCell (i) (hi : i ∈ s) :
      u.apply x i = if x i = m then u.cap else x i := by
    rw [Cut.apply, if_pos (covered hf hi)]
    split
    · rename_i e
      exact min_eq_right (lt.le.trans e.ge)
    · rename_i e
      exact min_eq_left ((le_second hi (lt_of_le_of_ne (le_top hi) e)).trans gap.le)
  have small (i) (hi : i ∈ s) (ne : x i ≠ m) : x i < u.cap :=
    (le_second hi (lt_of_le_of_ne (le_top hi) ne)).trans_lt gap
  have top : s.sup (u.apply x) = u.cap := by
    apply le_antisymm
    · exact Finset.sup_le_iff.mpr fun i hi => by
        rw [Cut.apply, if_pos (covered hf hi)]
        exact min_le_right _ _
    · obtain ⟨i, hi, eq⟩ := top_mem x l h
      have bound := le_sup (f := u.apply x) hi
      rw [atCell i hi, if_pos eq.symm] at bound
      exact bound
  have total : (∑ i ∈ s, x i) = (∑ i ∈ s, u.apply x i) +
      (m - u.cap) * (s.filter fun i => x i = m).card := by
    have price : (m - u.cap) * (s.filter fun i => x i = m).card =
        ∑ _i ∈ s.filter (fun i => x i = m), (m - u.cap) := by
      rw [sum_const, Nat.mul_comm]
      rfl
    rw [price, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [atCell i hi]
    change u.cap < m at lt
    split <;> omega
  change Stats.mk ((∑ i ∈ s, x i) - (m - u.cap) * (s.filter fun i => x i = m).card)
    u.cap (s.sup fun i => if x i < m then x i else 0)
    (s.filter fun i => x i = m).card = summary (u.apply x) s
  unfold summary
  dsimp only
  rw [total, Nat.add_sub_cancel, top]
  congr 1
  · apply sup_congr rfl
    intro i hi
    rw [atCell i hi]
    by_cases e : x i = m
    · simp [e]
    · simp [e, small i hi e, (small i hi e).trans (show u.cap < m from lt)]
  · apply congrArg Finset.card
    apply filter_congr
    intro i hi
    rw [atCell i hi]
    by_cases e : x i = m
    · simp [e]
    · simp [e, (small i hi e).ne]

theorem unchanged (stop : miss l h u.lo u.hi ∨ (stats x l h).top ≤ u.cap) :
    stats x l h = stats (u.apply x) l h := by
  apply stats_congr
  intro i hi
  unfold Cut.apply
  split
  · rename_i inside
    exact (min_eq_left ((le_top hi).trans (stop.resolve_left fun hm => outside hm hi inside))).symm
  · rfl

theorem update_correct (x : Nat → Nat) (l h : Nat) (u : Cut) (pos : 0 < u.cap) :
    (update x l h u).1 = stats (u.apply x) l h := by
  induction h generalizing l with
  | zero =>
    rw [update]
    try dsimp only
    split
    · exact unchanged ‹_›
    · rename_i active
      have easy := And.intro (leaf_full (not_or.mp active).1)
        (show (stats x l 0).second < u.cap by rwa [leaf_second])
      rw [if_pos easy]
      exact lower_correct easy.1 (lt_of_not_ge (not_or.mp active).2) easy.2
  | succ h ih =>
    rw [update]
    try dsimp only
    split
    · exact unchanged ‹_›
    rename_i active
    split
    · rename_i easy
      exact lower_correct easy.1 (lt_of_not_ge (not_or.mp active).2) easy.2
    try dsimp only
    rw [ih, ih, merge_stats]
end Complexity.Examples.SegmentBeats
