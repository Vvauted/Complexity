/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Bridge

/-! # Boundary checks for heap-backed range caps -/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats

/-- A larger push cannot be modeled by replacing the maximum unconditionally. -/
example (a : Stats) (c : Nat) (lt : a.top < c) : a.push c ≠ a.lower c := by
  rw [Stats.push_of_le _ _ lt.le]
  exact fun eq => lt.ne (congrArg Stats.top eq)

/-- At equality with the runner-up, the strict second would cease to be strict. -/
example {K l h : Nat} {x : Nat → Nat} (k : Keys K x l h)
    (a : Stats) (le : a.second ≤ a.top) :
    a.push a.second ≠ stats x l h := by
  intro eq
  have gap := k.bounds.1
  rw [← eq, Stats.push, min_eq_right le] at gap
  exact lt_irrefl _ gap

/-- Aliasing columns can invalidate a required post-state outright. -/
example {t : Views} {e : Heap} {p : Nat} {a : Stats}
    (same : t.mx = t.snd) (gap : a.second < a.top) : ¬Row t e p a := by
  intro row
  have mx := row.mx
  rw [same, row.snd] at mx
  exact gap.ne (Except.ok.inj mx)

/-- A zero cap can send a leaf down the recursive route. -/
example (l top : Nat) (pos : 0 < top) : action l (l+1) l (l+1) 0 top 0 = 2 := by
  unfold action
  split_ifs <;> omega

/-- A non-strict intermediate arithmetic bound does not discharge the call. -/
example {t : Views} {e : Heap} {K p l h B : Nat} {x : Nat → Nat} {u : Cut}
    (_r : Rep t K e p x l h) (hp : 0 < p) (idx : (p+1) * 2^h ≤ B)
    (_weak : K * 2^h ≤ B) (_pos : 0 < u.cap) (_sep : Separate t) : 0 < B := by
  fail_if_success have := _r.visit _sep hp idx (by omega) _pos
  have := Nat.le_mul_of_pos_right (p+1) (Nat.two_pow_pos h)
  omega

end Complexity.Examples.SegmentBeats
