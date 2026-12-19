/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Trace
import Examples.Language.SegmentBeats.Math.Operations
import Complexity.Language.Heap.Frame

/-! # Segment tree rows and local heap effects -/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats

/-- Value after the two unconditional writes in lower. -/
def Stats.push (a : Stats) (c : Nat) : Stats :=
  ⟨a.total - (a.top - c) * a.count, min a.top c, a.second, a.count⟩

theorem Stats.push_of_le (a : Stats) (c : Nat) (h : a.top ≤ c) : a.push c = a := by
  simp [push, Nat.sub_eq_zero_of_le h, min_eq_left h]

theorem Stats.push_of_lt (a : Stats) (c : Nat) (h : c < a.top) : a.push c = a.lower c := by
  simp [push, lower, min_eq_right h.le]

structure Separate (t : Views) : Prop where
  ma : t.mx.Disjoint t.snd
  mu : t.mx.Disjoint t.cnt
  ms : t.mx.Disjoint t.sm
  au : t.snd.Disjoint t.cnt
  as' : t.snd.Disjoint t.sm
  us : t.cnt.Disjoint t.sm

/-- Four successful reads include extent and index safety. -/
structure Row (t : Views) (e : Heap) (p : Nat) (a : Stats) : Prop where
  mx : e.read t.mx p = .ok a.top
  snd : e.read t.snd p = .ok a.second
  cnt : e.read t.cnt p = .ok a.count
  sm : e.read t.sm p = .ok a.total

/-- Binary array ancestry, inclusive. -/
inductive Below (p : Nat) : Nat → Prop where
  | root : Below p p
  | step {i j} : Below p i → j / 2 = i → i < j → Below p j

variable {t : Views} {e f : Heap} {p q i B c : Nat} {a b s : Stats}

theorem Below.le (d : Below p q) : p ≤ q := by
  induction d with
  | root => exact le_rfl
  | step _ _ lt ih => exact ih.trans lt.le

theorem Below.trans (d : Below p q) (r : Below q i) : Below p i := by
  induction r with
  | root => exact d
  | step _ eq lt ih => exact .step ih eq lt

theorem siblings (hp : 0 < p) (l : Below (p+p) q) (r : Below (p+p+1) q) : False := by
  induction l with
  | root => have := r.le; omega
  | @step i j d eq lt ih =>
    have := d.le
    cases r with
    | root => omega
    | step d' eq' _ => exact ih (by rwa [← eq, eq'])

/-- Every other row remains observable. -/
def Other (t : Views) (e f : Heap) (p : Nat) :=
  ∀ ⦃q a⦄, q ≠ p → Row t e q a → Row t f q a

private theorem away {v : Buffer .nat} {x : Nat} (w : e.write v p x = .ok f)
    (ne : q ≠ p) : f.read v q = e.read v q := by
  apply Heap.read_write_of_ne_cell w rfl
  omega

open Heap in
theorem Row.push (sep : Separate t) (r : Row t e p a)
    (mx : a.top < B) (cnt : a.count < B) (sm : a.total < B)
    (prod : (a.top - c) * a.count < B) :
    ∃ f, Lower t B p c e (a.push c).total f ∧ Row t f p (a.push c) ∧ Other t e f p := by
  obtain ⟨k, w⟩ := write_exists_of_read r.mx (min a.top c)
  obtain ⟨f, z⟩ := write_exists_of_read ((read_write_of_disjoint w sep.ms).trans r.sm)
    (a.push c).total
  refine ⟨f, .mk r.mx r.cnt r.sm mx cnt sm prod w z, ?_, ?_⟩
  · exact ⟨(read_write_of_disjoint z sep.ms.symm).trans (read_write w),
      by rw [read_write_of_disjoint z sep.as'.symm, read_write_of_disjoint w sep.ma]; exact r.snd,
      by rw [read_write_of_disjoint z sep.us.symm, read_write_of_disjoint w sep.mu]; exact r.cnt,
      read_write z⟩
  intro q b ne h
  exact ⟨by rw [read_write_of_disjoint z sep.ms.symm, away w ne]; exact h.mx,
    by rw [read_write_of_disjoint z sep.as'.symm, read_write_of_disjoint w sep.ma]; exact h.snd,
    by rw [read_write_of_disjoint z sep.us.symm, read_write_of_disjoint w sep.mu]; exact h.cnt,
    by rw [away z ne, read_write_of_disjoint w sep.ms]; exact h.sm⟩

theorem merge_fields (a b : Stats) :
    (a.merge b).second = runnerUp a.top b.top a.second b.second ∧
    (a.merge b).count = multiplicity a.top b.top a.count b.count := by
  rcases lt_trichotomy a.top b.top with h | h | h
  · simp [Stats.merge, runnerUp, multiplicity, h, h.ne, max_eq_right h.le]
  · simp [Stats.merge, runnerUp, multiplicity, h]
  · simp [Stats.merge, runnerUp, multiplicity, h, h.ne, h.not_gt, max_eq_left h.le,
      max_comm a.second b.top]

open Heap in
theorem Row.pull (sep : Separate t) (old : Row t e p s)
    (l : Row t e (p+p) a) (r : Row t e (p+p+1) b)
    (x : a.top < B) (y : b.top < B) (u : a.second < B) (v : b.second < B)
    (counts : a.count + b.count < B) (sum : a.total + b.total < B) :
    ∃ f, Pull t B p (p+p) (p+p+1) a.total b.total e f ∧
      Row t f p (a.merge b) ∧ Other t e f p := by
  obtain ⟨k, w⟩ := write_exists_of_read old.sm (a.total + b.total)
  obtain ⟨m, z⟩ := write_exists_of_read ((read_write_of_disjoint w sep.ms.symm).trans old.mx)
    (max a.top b.top)
  obtain ⟨n, j⟩ := write_exists_of_read
    (show m.read t.snd p = .ok s.second by
      rw [read_write_of_disjoint z sep.ma, read_write_of_disjoint w sep.as'.symm]; exact old.snd)
    (runnerUp a.top b.top a.second b.second)
  obtain ⟨f, k'⟩ := write_exists_of_read
    (show n.read t.cnt p = .ok s.count by
      rw [read_write_of_disjoint j sep.au, read_write_of_disjoint z sep.mu,
        read_write_of_disjoint w sep.us.symm]; exact old.cnt)
    (multiplicity a.top b.top a.count b.count)
  refine ⟨f, .mk l.mx r.mx l.snd r.snd l.cnt r.cnt x y u v counts sum w z j k', ?_, ?_⟩
  · constructor
    · rw [read_write_of_disjoint k' sep.mu.symm, read_write_of_disjoint j sep.ma.symm]
      exact read_write z
    · rw [read_write_of_disjoint k' sep.au.symm, (merge_fields a b).1]; exact read_write j
    · rw [(merge_fields a b).2]; exact read_write k'
    · rw [read_write_of_disjoint k' sep.us, read_write_of_disjoint j sep.as',
        read_write_of_disjoint z sep.ms]; exact read_write w
  intro q d ne h
  constructor
  · rw [read_write_of_disjoint k' sep.mu.symm, read_write_of_disjoint j sep.ma.symm,
      away z ne, read_write_of_disjoint w sep.ms.symm]; exact h.mx
  · rw [read_write_of_disjoint k' sep.au.symm, away j ne, read_write_of_disjoint z sep.ma,
      read_write_of_disjoint w sep.as'.symm]; exact h.snd
  · rw [away k' ne, read_write_of_disjoint j sep.au, read_write_of_disjoint z sep.mu,
      read_write_of_disjoint w sep.us.symm]; exact h.cnt
  · rw [read_write_of_disjoint k' sep.us, read_write_of_disjoint j sep.as',
      read_write_of_disjoint z sep.ms, away w ne]; exact h.sm

end Complexity.Examples.SegmentBeats
