/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Logical intervals, their summaries and pointwise cuts -/

namespace Complexity.Examples.SegmentBeats
open Finset

structure Cut where
  lo : Nat
  hi : Nat
  cap : Nat

def Cut.apply (u : Cut) (x : Nat → Nat) (i : Nat) :=
  if u.lo ≤ i ∧ i < u.hi then min (x i) u.cap else x i

structure Stats where
  total : Nat
  top : Nat
  second : Nat
  count : Nat
  deriving DecidableEq

def cells (l h : Nat) := Ico l (l + 2^h)

def vals (x : Nat → Nat) (l h : Nat) := (cells l h).image x

def summary (x : Nat → Nat) (s : Finset Nat) : Stats :=
  let m := s.sup x
  ⟨∑ i ∈ s, x i, m, s.sup (fun i => if x i < m then x i else 0),
   (s.filter fun i => x i = m).card⟩

def stats (x : Nat → Nat) (l h : Nat) := summary x (cells l h)

def Stats.lower (a : Stats) (c : Nat) : Stats :=
  ⟨a.total - (a.top - c) * a.count, c, a.second, a.count⟩

def Stats.merge (a b : Stats) : Stats :=
  let m := max a.top b.top
  ⟨a.total + b.total, m,
   max (if a.top < m then a.top else a.second) (if b.top < m then b.top else b.second),
   (if a.top = m then a.count else 0) + (if b.top = m then b.count else 0)⟩

theorem split_cells (l h : Nat) :
    cells l (h+1) = cells l h ∪ cells (l+2^h) h := by
  ext i
  simp only [cells, mem_Ico, mem_union, pow_succ]
  omega

theorem apart (l h : Nat) : Disjoint (cells l h) (cells (l+2^h) h) := by
  simp only [disjoint_left, cells, mem_Ico]
  omega

theorem nonempty_cells (l h : Nat) : (cells l h).Nonempty :=
  ⟨l, mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩⟩

variable {x y : Nat → Nat} {l h i : Nat} {u : Cut}

theorem le_top (hi : i ∈ cells l h) : x i ≤ (stats x l h).top :=
  le_sup (f := x) hi

theorem top_mem (x : Nat → Nat) (l h : Nat) :
    ∃ i ∈ cells l h, (stats x l h).top = x i :=
  exists_mem_eq_sup _ (nonempty_cells l h) x

theorem le_second (hi : i ∈ cells l h) (lt : x i < (stats x l h).top) :
    x i ≤ (stats x l h).second := by
  have t := le_sup (f := fun k => if x k < (stats x l h).top then x k else 0) hi
  dsimp only at t
  rw [if_pos lt] at t
  exact t

theorem stats_congr (eq : ∀ i ∈ cells l h, x i = y i) :
    stats x l h = stats y l h := by
  unfold stats summary
  dsimp only
  rw [sum_congr rfl eq, sup_congr rfl eq]
  congr 1
  · exact sup_congr rfl fun i hi => by rw [eq i hi]
  · exact congrArg Finset.card (filter_congr fun i hi => by rw [eq i hi])

private theorem partSecond (s : Finset Nat) (m : Nat) (hm : s.sup x ≤ m) :
    (s.sup fun i => if x i < m then x i else 0) =
      if (summary x s).top < m then (summary x s).top else (summary x s).second := by
  rcases hm.eq_or_lt with rfl | lt
  · exact (if_neg (lt_irrefl (s.sup x))).symm
  · rw [if_pos (show (summary x s).top < m from lt)]
    exact sup_congr rfl fun _ hi => if_pos ((le_sup hi).trans_lt lt)

private theorem partCount (s : Finset Nat) (m : Nat) (hm : s.sup x ≤ m) :
    (s.filter fun i => x i = m).card =
      if (summary x s).top = m then (summary x s).count else 0 := by
  rcases hm.eq_or_lt with rfl | lt
  · exact (if_pos (rfl : (summary x s).top = s.sup x)).symm
  · rw [if_neg (show (summary x s).top ≠ m from lt.ne)]
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hi => ((le_sup hi).trans_lt lt).ne)

theorem merge_stats (x : Nat → Nat) (l h : Nat) :
    (stats x l h).merge (stats x (l+2^h) h) = stats x l (h+1) := by
  unfold stats
  rw [split_cells]
  generalize hs : cells l h = s
  generalize ht : cells (l+2^h) h = t
  have d := apart l h
  rw [hs, ht] at d
  have fd (p : Nat → Prop) [DecidablePred p] :
      Disjoint (s.filter p) (t.filter p) :=
    d.mono (filter_subset _ _) (filter_subset _ _)
  simp only [Stats.merge, summary, sum_union d, sup_union,
    filter_union, card_union_of_disjoint (fd _)]
  rw [partSecond s _ (le_max_left (s.sup x) (t.sup x)),
    partSecond t _ (le_max_right (s.sup x) (t.sup x)),
    partCount s _ (le_max_left (s.sup x) (t.sup x)),
    partCount t _ (le_max_right (s.sup x) (t.sup x))]
  rfl
end Complexity.Examples.SegmentBeats
