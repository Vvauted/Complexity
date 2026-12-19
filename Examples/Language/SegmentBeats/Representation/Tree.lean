/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Representation.Storage
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Logical values under implicit caps

The children may still describe an older array. Its strict second is retained
at the parent, so every value clipped there belongs to one maximum class.
-/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats Finset

variable {t : Views} {K p B l h c : Nat} {e f : Heap} {x y : Nat → Nat}

def Keys (K : Nat) (x : Nat → Nat) (l h : Nat) :=
  ∀ i ∈ cells l h, 0 < x i ∧ x i ≤ K

theorem Keys.cut (k : Keys K x l h) (u : Cut) (pos : 0 < u.cap) :
    Keys K (u.apply x) l h := by
  intro i hi
  have := k i hi
  unfold Cut.apply
  split <;> omega

theorem Keys.bounds (k : Keys K x l h) :
    (stats x l h).second < (stats x l h).top ∧ (stats x l h).top ≤ K ∧
    (stats x l h).count ≤ 2^h ∧ (stats x l h).total ≤ K * 2^h := by
  obtain ⟨j, hj, eq⟩ := top_mem x l h
  have pos : 0 < (stats x l h).top := eq.symm ▸ (k j hj).1
  have card : (cells l h).card = 2^h := by simp [cells]
  refine ⟨?_, eq.le.trans (k j hj).2, (card_filter_le _ _).trans card.le, ?_⟩
  · change ((cells l h).sup fun i => if x i < (stats x l h).top then x i else 0) < _
    obtain ⟨i, _, e⟩ := exists_mem_eq_sup _ (nonempty_cells l h)
      (fun i => if x i < (stats x l h).top then x i else 0)
    rw [e]
    split <;> assumption
  · calc
      _ ≤ ∑ _i ∈ cells l h, K := sum_le_sum fun i hi => (k i hi).2
      _ = _ := by rw [sum_const, card, Nat.mul_comm K]; rfl

theorem child_second {j d : Nat} (sub : cells j d ⊆ cells l h) :
    (stats x j d).second ≤ (stats x l h).second := by
  obtain ⟨i, hi, eq⟩ := top_mem x j d
  have le := eq.le.trans (le_top (x := x) (sub hi))
  change ((cells j d).sup fun i => if x i < (stats x j d).top then x i else 0) ≤ _
  obtain ⟨a, ha, e⟩ := exists_mem_eq_sup _ (nonempty_cells j d)
    (fun i => if x i < (stats x j d).top then x i else 0)
  rw [e]
  split
  · exact le_second (sub ha) (lt_of_lt_of_le ‹_› le)
  · exact Nat.zero_le _

/-- Children share a stale witness, observed only on their respective intervals. -/
inductive Rep (t : Views) (K : Nat) (e : Heap) :
    Nat → (Nat → Nat) → Nat → Nat → Prop where
  | leaf {p x l} (keys : Keys K x l 0) (row : Row t e p (stats x l 0)) :
      Rep t K e p x l 0
  | fork {p x l h y} (keys : Keys K x l (h+1)) (row : Row t e p (stats x l (h+1)))
      (second : (stats y l (h+1)).second = (stats x l (h+1)).second)
      (logical : ∀ i ∈ cells l (h+1), x i = min (y i) (stats x l (h+1)).top)
      (left : Rep t K e (p+p) y l h) (right : Rep t K e (p+p+1) y (l+2^h) h) :
      Rep t K e p x l (h+1)

theorem Rep.keys (r : Rep t K e p x l h) : Keys K x l h := by cases r <;> assumption

theorem Rep.row (r : Rep t K e p x l h) : Row t e p (stats x l h) := by cases r <;> assumption

theorem Rep.clean (k : Keys K x l (h+1)) (row : Row t e p (stats x l (h+1)))
    (a : Rep t K e (p+p) x l h) (b : Rep t K e (p+p+1) x (l+2^h) h) :
    Rep t K e p x l (h+1) :=
  .fork k row rfl (fun _ hi => (min_eq_left (le_top hi)).symm) a b

theorem Rep.frame (r : Rep t K e p x l h) (hp : 0 < p)
    (pres : ∀ ⦃q a⦄, Below p q → Row t e q a → Row t f q a) :
    Rep t K f p x l h := by
  induction r with
  | leaf k row => exact .leaf k (pres .root row)
  | fork k row sec log _ _ il ir =>
    refine .fork k (pres .root row) sec log (il (by omega) ?_) (ir (by omega) ?_)
    · exact fun _ _ d => pres ((Below.step .root (by omega) (by omega)).trans d)
    · exact fun _ _ d => pres ((Below.step .root (by omega) (by omega)).trans d)

/-- Replacing a root leaves older children valid even across repeated caps. -/
theorem Rep.replace (r : Rep t K e p x l h) (hp : 0 < p)
    (other : Other t e f p) (row : Row t f p (stats y l h))
    (keys : Keys K y l h) (sec : (stats x l h).second = (stats y l h).second)
    (top : (stats y l h).top ≤ (stats x l h).top)
    (log : ∀ i ∈ cells l h, y i = min (x i) (stats y l h).top) :
    Rep t K f p y l h := by
  cases r with
  | leaf => exact .leaf keys row
  | fork _ _ s g a b =>
    refine .fork keys row (s.trans sec) ?_ (a.frame (by omega) ?_) (b.frame (by omega) ?_)
    · intro i hi
      rw [log i hi, g i hi, min_assoc, min_eq_right top]
    · intro q d sub
      have := sub.le
      exact other (by omega)
    · intro q d sub
      have := sub.le
      exact other (by omega)

theorem Rep.congr (r : Rep t K e p x l h) (hp : 0 < p)
    (eq : ∀ i ∈ cells l h, x i = y i) : Rep t K e p y l h := by
  have s := stats_congr eq
  apply r.replace hp (fun _ _ _ a => a) (s ▸ r.row)
  · intro i hi
    rw [← eq i hi]
    exact r.keys i hi
  · rw [s]
  · rw [s]
  · intro i hi
    rw [eq i hi, min_eq_left (le_top hi)]

/-- Lower consumes only pre-state facts, including the ineffective case. -/
theorem Rep.push (r : Rep t K e p x l h) (sep : Separate t) (hp : 0 < p)
    (fit : K * 2^h < B) (gap : (stats x l h).second < c)
    (log : ∀ i ∈ cells l h, y i = min (x i) c) :
    ∃ f, Lower t B p c e (stats y l h).total f ∧ Rep t K f p y l h ∧ Other t e f p := by
  obtain ⟨_, mx, cnt, sm⟩ := r.keys.bounds
  have kB := (Nat.le_mul_of_pos_right K (Nat.two_pow_pos h)).trans_lt fit
  have kp := (r.keys _ (nonempty_cells l h).choose_spec).1.trans_le
    (r.keys _ (nonempty_cells l h).choose_spec).2
  obtain ⟨f, w, row, other⟩ := r.row.push sep (mx.trans_lt kB)
    (cnt.trans_lt ((Nat.le_mul_of_pos_left _ kp).trans_lt fit)) (sm.trans_lt fit)
    ((Nat.mul_le_mul ((Nat.sub_le _ c).trans mx) cnt).trans_lt fit)
  rcases le_or_gt (stats x l h).top c with le | lt
  · have eq : ∀ i ∈ cells l h, x i = y i := fun i hi =>
      (log i hi).trans (min_eq_left ((le_top hi).trans le)) |>.symm
    rw [Stats.push_of_le _ _ le] at w row
    refine ⟨f, by rw [← stats_congr eq]; exact w, ?_, other⟩
    exact (r.replace hp other row r.keys rfl le_rfl
      (fun i hi => (min_eq_left (le_top hi)).symm)).congr hp eq
  let u : Cut := ⟨l, l + 2^h, c⟩
  have cov : full l h u.lo u.hi := ⟨le_rfl, le_rfl⟩
  have eq : ∀ i ∈ cells l h, u.apply x i = y i := by
    intro i hi
    rw [Cut.apply, if_pos (covered cov hi), log i hi]
  have s := (lower_correct (u := u) cov lt gap).trans (stats_congr eq)
  rw [Stats.push_of_lt _ _ lt, s] at w row
  refine ⟨f, w, r.replace hp other row ?_ ?_ ?_ ?_, other⟩
  · intro i hi
    rw [← eq i hi]
    exact r.keys.cut u (Nat.zero_le _ |>.trans_lt gap) i hi
  · rw [← s]; rfl
  · rw [← s]; exact lt.le
  · rw [← s]; exact log

end Complexity.Examples.SegmentBeats
