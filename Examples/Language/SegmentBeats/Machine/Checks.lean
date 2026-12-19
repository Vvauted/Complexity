/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Execution

/-! # Failure boundaries for the range update execution -/

namespace Complexity.Language.Examples.SegmentBeats

variable {t : Views} {B p cap x u ql qr lo hi s n d : Nat} {h f : Heap}

/-- Even a disjoint query reads the maximum before routing. -/
theorem no_visit_on_fault {fault : Heap.Error} (bad : h.read t.mx p = .error fault) :
    ¬ Visit t B ql qr cap p lo hi h s f n d := by
  intro run
  cases run <;> simp_all

/-- A legitimate index cannot compensate for an overflowing reduction.
This applies to the given arithmetic bound, not larger word widths. -/
theorem no_lower_on_overflow (mx : h.read t.mx p = .ok x)
    (cnt : h.read t.cnt p = .ok u) (large : B ≤ (x-cap)*u) :
    ¬ Lower t B p cap h s f := by
  intro run
  cases run with
  | mk a b _ _ _ _ prod _ _ =>
    rw [mx] at a
    rw [cnt] at b
    cases a
    cases b
    exact (Nat.not_lt_of_ge large) prod

end Complexity.Language.Examples.SegmentBeats
