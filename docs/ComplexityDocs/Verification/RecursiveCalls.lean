/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.PeakCompiled
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls

/-!
# Select a recursive measurement at the reached interval

[Maximum by bisection](##Examples.Language.PeakCompiled) calls the
same function twice. Each half needs its own `Run`, a measured return
at that interval. `arena_measure +calls recursive (peak_total a)`
pairs each applicable local measurement with the source theorem.
The first call returns the heap required by the second.

The measurements below are available in reverse order. Their offsets
distinguish them even for equally long halves. The call depth is shared
and the work adds. Supply the two mathematical facts `depth_half` and
`work_half` to justify those bounds.
-/

namespace ComplexityDocs.Verification.RecursiveCalls

open Complexity.Language Complexity.Language.Examples.Peak Complexity.BinarySplit Ram.LanguageCompiler

variable {w limit cursor lo n : Nat} {xs : Buffer .nat} {h : Heap} {a : Array Nat}
  (two : 2 ≤ n) (width : 2 < 2 ^ w) (obs : xs.Contents h a)
  (bound : lo + n ≤ a.size) (fits : xs.length < 2 ^ w)
  (small : ∀ i (hi : i < a.size), a[i] < 2 ^ w)

include two width obs bound fits small in
/-- Infer the two calls from their entries, including the current cursor. -/
theorem halves : Run w limit cursor xs h lo n (work toll n) := by
  have size := obs.size_eq
  have room := depth_half two
  have right := measured (limit := limit) (cursor := cursor)
    (lo := lo + n / 2) (n := n - n / 2) width obs (by omega) fits small
  have left := measured (limit := limit) (cursor := cursor)
    (lo := lo) (n := n / 2) width obs (by omega) fits small
  -- A measurement at a different cursor cannot supply the left call.
  fail_if_success
    clear left
    have stale := measured (limit := limit) (cursor := cursor + 1)
      (lo := lo) (n := n / 2) width obs (by omega) fits small
    arena_measure +calls recursive (peak_total a)
  -- A theorem limited to longer intervals excludes the legal case n = 2.
  fail_if_success
    have restricted : 2 < n → Run w limit cursor xs h lo (n / 2) (work toll (n / 2)) :=
      fun _ => left
    clear left
    arena_measure +calls recursive (peak_total a)
  arena_measure +calls recursive (peak_total a)
  case budget =>
    refine le_trans ?_ (work_half toll two)
    ram_bound [toll]

/-!
## When both prices apply

`work_le` gives another valid price for the same left call. Its affine
allowance plus the right child's work already exceeds the whole parent
budget. The following comparison uses the unchanged bisection toll.
The target budget must play no role in choosing a measurement.
-/

private theorem coarseExceeds (k : Nat) (pos : 0 < k) {n : Nat} (two : 2 ≤ n) :
    work k n < (2 * (n / 2) + 1) * k + work k (n - n / 2) := by
  rw [← work_split_eq k (half_pos two) (sub_half_pos two)
    (Nat.add_sub_of_le (Nat.div_le_self n 2)), work_eq_of_pos k (half_pos two)]
  rw [add_right_comm, ← Nat.succ_mul]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) pos) _

include two in
example : work toll n < (2 * (n / 2) + 1) * toll + work toll (n - n / 2) :=
  coarseExceeds toll (by decide) two

include two width obs bound fits in
/-- Use explicit pairs to resolve ambiguity at the left entry. -/
theorem chooseHalves
    (left : Run w limit cursor xs h lo (n / 2) (work toll (n / 2)))
    (right : Run w limit cursor xs h (lo + n / 2) (n - n / 2) (work toll (n - n / 2))) :
    Run w limit cursor xs h lo n (work toll n) := by
  have size := obs.size_eq
  have room := depth_half two
  have loose := ArenaReturns.mono left (work_le toll (n / 2))
  fail_if_success arena_measure +calls recursive (peak_total a)
  arena_measure +calls [(left, peak_total a), (right, peak_total a)]
  case budget =>
    refine le_trans ?_ (work_half toll two)
    ram_bound [toll]

end ComplexityDocs.Verification.RecursiveCalls
