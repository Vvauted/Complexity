/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Amortized

/-! # Boundary checks for the logical traversal -/

namespace Complexity.Examples.SegmentBeats
open Finset

-- A zero cap collides with the missing-second sentinel, even at a leaf.
example (v : Nat) (hv : 0 < v) :
    (update (fun _ => v) 0 0 ⟨0, 1, 0⟩).1 ≠
      stats ((Cut.mk 0 1 0).apply (fun _ => v)) 0 0 := by
  intro eq
  have e := congrArg Stats.top eq
  rw [update] at e
  simp [stats, summary, cells, miss, full, Cut.apply, Nat.ne_of_gt hv] at e

-- At equality the two largest classes collide. Fast lowering must be skipped.
example (x : Nat → Nat) (l h : Nat) (u : Cut)
    (hf : full l (h+1) u.lo u.hi) (lt : u.cap < (stats x l (h+1)).top)
    (eq : (stats x l (h+1)).second = u.cap) :
    3 ≤ (update x l (h+1) u).2 := by
  have hit : ¬miss l (h+1) u.lo u.hi := by
    obtain ⟨i, hi⟩ := nonempty_cells l (h+1)
    exact fun hm => outside hm hi (covered hf hi)
  rw [update]
  simp only [hit, not_le.mpr lt, eq, lt_self_iff_false, or_self, and_false, if_false]
  have a := visits_pos x l h u
  have b := visits_pos x (l+2^h) h u
  omega

end Complexity.Examples.SegmentBeats
