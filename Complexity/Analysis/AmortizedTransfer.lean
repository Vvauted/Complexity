/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.Amortized
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Defs

/-! # Transfer a potential bound to measured steps -/

namespace Finset

variable {α : Type*} [Semiring α] [PartialOrder α] [IsOrderedCancelAddMonoid α] [ZeroLEOneClass α]

/-- Transfer a local potential inequality to one measured step. The scale
applies to both endpoint potentials and the allowance `c`. The step pays
the separate overhead `b` once. -/
theorem transfer_step_le
    {steps units K c b : Nat} {before after charge : α}
    (cost : steps ≤ K * (units + c) + b)
    (localBound : (units : α) + after ≤ charge + before) :
    (steps : α) + (K : α) * after ≤
      ((K : α) * (charge + (c : α)) + (b : α)) + (K : α) * before := by
  have measured := nsmul_le_nsmul_left (show (0 : α) ≤ 1 from zero_le_one) cost
  simp only [nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul] at measured
  refine (_root_.add_le_add_left measured _).trans ?_
  rw [add_right_comm _ (b : α), add_right_comm _ (b : α), ← mul_add, ← mul_add]
  apply _root_.add_le_add_left
  rw [add_right_comm _ _ after, add_right_comm _ _ before]
  simpa only [nsmul_eq_mul] using
    nsmul_le_nsmul_right (_root_.add_le_add_left localBound (c : α)) K

/-- A cost given by a product alone. Keeping the product literal in the
premise avoids reducing a large scale while matching an added zero. -/
theorem transfer_step_mul_le
    {steps units K c : Nat} {before after charge : α}
    (cost : steps ≤ K * (units + c))
    (localBound : (units : α) + after ≤ charge + before) :
    (steps : α) + (K : α) * after ≤
      (K : α) * (charge + (c : α)) + (K : α) * before := by
  simpa only [Nat.cast_zero, add_zero] using
    transfer_step_le (b := 0) (Nat.le_trans cost (Nat.le_add_right _ 0)) localBound

/-- Transfer varying amortized charges to a measured sequence. The scale
applies to the units and their fixed allowance, while each step pays
the separate overhead `b`. Both endpoint potentials retain the scale. -/
theorem sum_range_transfer_le
    {m K c b : Nat} {steps units : Nat → Nat} {charge potential : Nat → α}
    (cost : ∀ i, i < m → steps i ≤ K * (units i + c) + b)
    (localBound : ∀ i, i < m → (units i : α) + potential (i + 1) ≤ charge i + potential i) :
    ((∑ i ∈ range m, steps i : Nat) : α) + (K : α) * potential m ≤
      (K : α) * ((∑ i ∈ range m, charge i) + (m : α) * (c : α) + potential 0) +
        (m : α) * (b : α) := by
  have total : (∑ i ∈ range m, steps i) ≤ ∑ i ∈ range m, (K * (units i + c) + b) :=
    sum_le_sum fun i hi => cost i (mem_range.mp hi)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at total
  simp only [sum_const, card_range, Nat.nsmul_eq_mul] at total
  -- Cast the natural bound by scaling the nonnegative element 1.
  have measured := nsmul_le_nsmul_left (show (0 : α) ≤ 1 from zero_le_one) total
  simp only [nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at measured
  have amortized := sum_range_add_potential_le (cost := fun i => (units i : α)) localBound
  rw [Nat.cast_sum]
  refine (_root_.add_le_add_left measured _).trans ?_
  rw [add_right_comm, ← mul_add]
  apply _root_.add_le_add_left
  rw [add_right_comm _ _ (potential m), add_right_comm _ _ (potential 0)]
  -- Scaling the telescoped inequality by a natural number preserves order.
  simpa only [nsmul_eq_mul] using
    nsmul_le_nsmul_right (_root_.add_le_add_left amortized ((m : α) * (c : α))) K

/-- A constant charge factors with the fixed allowance inside the scale. -/
theorem sum_range_transfer_const_le
    {m K c b : Nat} {steps units : Nat → Nat} {charge : α} {potential : Nat → α}
    (cost : ∀ i, i < m → steps i ≤ K * (units i + c) + b)
    (localBound : ∀ i, i < m → (units i : α) + potential (i + 1) ≤ charge + potential i) :
    ((∑ i ∈ range m, steps i : Nat) : α) + (K : α) * potential m ≤
      (K : α) * ((m : α) * (charge + (c : α)) + potential 0) + (m : α) * (b : α) := by
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_add] using
    sum_range_transfer_le (charge := fun _ => charge) cost localBound

end Finset
