/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Representation.Tree

/-! # From lazy segment tree representation to actual heap visits

The bound B covers indices and intermediate arithmetic. It is independent
of execution time. No post-state representation or visit estimate is required.
-/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats

variable {t : Views} {K B p l h : Nat} {x : Nat → Nat} {e f : Heap} {u : Cut}

/-- Other subtrees can be used again even on the same four views. -/
def OutsideTree (t : Views) (e f : Heap) (p : Nat) :=
  ∀ ⦃q a⦄, ¬Below p q → Row t e q a → Row t f q a

theorem route_eq (l h : Nat) (u : Cut) (a : Stats) :
    action l (l+2^h) u.lo u.hi u.cap a.top a.second =
      if miss l h u.lo u.hi ∨ a.top ≤ u.cap then 0
      else if full l h u.lo u.hi ∧ a.second < u.cap then 1 else 2 := by
  unfold action miss full
  split_ifs <;> omega

/-- Admissibility of both pushes comes from the *old* interval and
the current strict second, including when one child is already smaller. -/
theorem Rep.children (r : Rep t K e p x l (h+1)) (sep : Separate t) (hp : 0 < p)
    (fit : K * 2^h < B) :
    ∃ m f, Lower t B (p+p) (stats x l (h+1)).top e (stats x l h).total m ∧
      Lower t B (p+p+1) (stats x l (h+1)).top m (stats x (l+2^h) h).total f ∧
      Rep t K f (p+p) x l h ∧ Rep t K f (p+p+1) x (l+2^h) h ∧
      Other t e m (p+p) ∧ Other t m f (p+p+1) := by
  cases r with
  | @fork _ _ _ _ y k _ sec log a b =>
    have gap := sec.le.trans_lt k.bounds.1
    have sl : cells l h ⊆ cells l (h+1) := by rw [split_cells]; exact Finset.subset_union_left
    have sr : cells (l+2^h) h ⊆ cells l (h+1) := by rw [split_cells]; exact Finset.subset_union_right
    obtain ⟨m, wl, left, ol⟩ := a.push sep (by omega) fit
      ((child_second sl).trans_lt gap) (fun i hi => log i (sl hi))
    have b' : Rep t K m (p+p+1) y (l+2^h) h := by
      apply b.frame (by omega)
      intro q d sub
      have := sub.le
      exact ol (by omega)
    obtain ⟨f, wr, right, or'⟩ := b'.push sep (by omega) fit
      ((child_second sr).trans_lt gap) (fun i hi => log i (sr hi))
    refine ⟨m, f, wl, wr, left.frame (by omega) ?_, right, ol, or'⟩
    intro q d sub
    exact or' (fun eq => siblings hp sub (eq.symm ▸ Below.root))

theorem Rep.join (old : Row t e p (stats x l (h+1))) (sep : Separate t) (hp : 0 < p)
    (fit : K * 2^(h+1) < B) (k : Keys K (u.apply x) l (h+1))
    (a : Rep t K e (p+p) (u.apply x) l h)
    (b : Rep t K e (p+p+1) (u.apply x) (l+2^h) h) :
    ∃ f, Pull t B p (p+p) (p+p+1) (stats (u.apply x) l h).total
        (stats (u.apply x) (l+2^h) h).total e f ∧
      Rep t K f p (u.apply x) l (h+1) ∧ Other t e f p := by
  obtain ⟨sa, ma, ca, ta⟩ := a.keys.bounds
  obtain ⟨sb, mb, cb, tb⟩ := b.keys.bounds
  have kb := (Nat.le_mul_of_pos_right K (Nat.two_pow_pos (h+1))).trans_lt fit
  have kp := (k _ (nonempty_cells l (h+1)).choose_spec).1.trans_le
    (k _ (nonempty_cells l (h+1)).choose_spec).2
  have nb := (Nat.le_mul_of_pos_left _ kp).trans_lt fit
  rw [pow_succ] at nb fit
  rw [← Nat.mul_assoc] at fit
  obtain ⟨f, w, row, other⟩ := old.pull sep a.row b.row (ma.trans_lt kb) (mb.trans_lt kb)
    (sa.trans (ma.trans_lt kb)) (sb.trans (mb.trans_lt kb)) (by omega) (by omega)
  rw [merge_stats] at row
  refine ⟨f, w, .clean k row (a.frame (by omega) ?_) (b.frame (by omega) ?_), other⟩
  all_goals
    intro q d sub
    have := sub.le
    exact other (by omega)

/-- Build the entire machine trace and preserve the invariant for the next call. -/
theorem Rep.visit (r : Rep t K e p x l h) (sep : Separate t) (hp : 0 < p)
    (idx : (p+1) * 2^h ≤ B) (fit : K * 2^h < B) (pos : 0 < u.cap) :
    ∃ f d, Visit t B u.lo u.hi u.cap p l (l+2^h) e
        (stats (u.apply x) l h).total f (update x l h u).2 d ∧
      d ≤ h ∧ Rep t K f p (u.apply x) l h ∧ OutsideTree t e f p := by
  induction h using Nat.strongRecOn generalizing p l e with
  | ind h ih =>
    have row := r.row
    have k := r.keys
    obtain ⟨sec, top, _, sm⟩ := k.bounds
    have mx := top.trans_lt ((Nat.le_mul_of_pos_right K (Nat.two_pow_pos h)).trans_lt fit)
    have snd := sec.trans mx
    have act := route_eq l h u (stats x l h)
    rw [update.eq_def]
    try dsimp only
    by_cases stop : miss l h u.lo u.hi ∨ (stats x l h).top ≤ u.cap
    · rw [if_pos stop] at act ⊢
      refine ⟨e, 0, ?_, Nat.zero_le _, r.congr hp ?_, fun _ _ _ a => a⟩
      · rw [← unchanged stop]
        exact .skip row.mx row.snd mx snd act row.sm (sm.trans_lt fit)
      · intro i hi
        unfold Cut.apply
        split
        · rename_i inside
          exact (min_eq_left ((le_top hi).trans
            (stop.resolve_left fun m => outside m hi inside))).symm
        · rfl
    rw [if_neg stop] at act ⊢
    by_cases easy : full l h u.lo u.hi ∧ (stats x l h).second < u.cap
    · rw [if_pos easy] at act ⊢
      obtain ⟨f, w, rep, other⟩ := r.push (y := u.apply x) sep hp fit easy.2
        (fun i hi => by rw [Cut.apply, if_pos (covered easy.1 hi)])
      refine ⟨f, 0, .cut row.mx row.snd mx snd act w, Nat.zero_le _, rep, ?_⟩
      intro q a out
      exact other (fun eq => out (eq.symm ▸ Below.root))
    rw [if_neg easy] at act ⊢
    cases h with
    | zero => exact False.elim (easy ⟨leaf_full (not_or.mp stop).1, by rwa [leaf_second]⟩)
    | succ h =>
      have dl : Below p (p+p) := .step .root (by omega) (by omega)
      have dr : Below p (p+p+1) := .step .root (by omega) (by omega)
      have ir : (p+p+1+1) * 2^h ≤ B := by
        rw [show p+p+1+1 = (p+1)*2 by omega, Nat.mul_assoc, Nat.mul_comm 2, ← pow_succ]
        exact idx
      have il := (Nat.mul_le_mul_right (2^h) (Nat.le_succ (p+p+1))).trans ir
      have small : K * 2^h < B := by
        rw [pow_succ, ← Nat.mul_assoc] at fit
        omega
      have idx' := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)).trans ir
      obtain ⟨m, n, wl, wr, a, b, ol, or'⟩ := r.children sep hp small
      obtain ⟨j, d, vl, hd, la, fl⟩ := ih h (by omega) a (by omega) il small
      have b' := b.frame (f := j) (by omega) (fun _ _ sub => fl (fun z => siblings hp z sub))
      obtain ⟨k', d', vr, hd', rb, fr⟩ := ih h (by omega) b' (by omega) ir small
      have la' := la.frame (f := k') (by omega) (fun _ _ sub => fr (siblings hp sub))
      have preserve : ∀ ⦃q a⦄, ¬ Below (p+p) q → ¬ Below (p+p+1) q →
          Row t e q a → Row t k' q a := by
        intro q payload left right old
        have neL : q ≠ p+p := fun eq => left (eq.symm ▸ Below.root)
        have neR : q ≠ p+p+1 := fun eq => right (eq.symm ▸ Below.root)
        exact fr right (fl left (or' neR (ol neL old)))
      have keep : OutsideTree t e k' p := fun _ _ out =>
        preserve (fun z => out (dl.trans z)) (fun z => out (dr.trans z))
      have old : Row t k' p (stats x l (h+1)) :=
        preserve (fun z => by have := z.le; omega) (fun z => by have := z.le; omega) row
      obtain ⟨f, pull, rep, other⟩ := Rep.join old sep hp fit (k.cut u pos) la' rb
      refine ⟨f, max d d' + 1, ?_, by omega, rep, ?_⟩
      · have mid : middle l (l + 2^(h+1)) = l + 2^h := by
          unfold middle
          rw [pow_succ]
          omega
        rw [← mid] at vl
        rw [show l+2^h+2^h = l+2^(h+1) by rw [pow_succ]; omega, ← mid] at vr
        rw [← mid] at pull
        have v := Visit.split row.mx row.snd mx snd act (by omega) wl wr vl vr pull
        rw [mid] at v
        have sum := congrArg Stats.total (merge_stats (u.apply x) l h)
        change (stats (u.apply x) l h).total + (stats (u.apply x) (l+2^h) h).total = _ at sum
        rw [sum] at v
        change Visit _ _ _ _ _ _ _ _ _ _ _ (1 + (update x l h u).2 +
          (update x (l+2^h) h u).2) _
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact v
      · intro q a out old
        exact other (fun eq => out (eq.symm ▸ Below.root)) (keep out old)

end Complexity.Examples.SegmentBeats
