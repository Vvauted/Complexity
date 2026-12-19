/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Data.Nat.Log

/-!
# Work and depth of binary splits

Splitting a positive size into two positive parts preserves the total leaf
count. With one toll per node this gives a linear work budget even for an
unbalanced split. Splitting into halves also gives logarithmic depth when
the two calls run in sequence. Depth counts edges below the current node.

These arithmetic facts leave the program's local cost, actual calls and
stack layout to the execution proof.
-/

namespace Complexity.BinarySplit

theorem half_pos {n : Nat} (hn : 2 ≤ n) : 0 < n / 2 := by omega

theorem sub_half_pos {n : Nat} (hn : 2 ≤ n) : 0 < n - n / 2 := by omega

theorem half_lt {n : Nat} (hn : 2 ≤ n) : n / 2 < n := by omega

theorem sub_half_lt {n : Nat} (hn : 2 ≤ n) : n - n / 2 < n := by omega

/-- Additional nesting for recursive halving down to singletons. -/
def depth (n : Nat) : Nat := Nat.clog 2 n

@[simp] theorem depth_zero : depth 0 = 0 := by simp [depth]

@[simp] theorem depth_one : depth 1 = 0 := by simp [depth]

/-- On a non-leaf, the depth is the significant-bit length of `n - 1`. -/
theorem depth_eq_log2 {n : Nat} (hn : 2 ≤ n) : depth n = (n - 1).log2 + 1 := by
  simpa only [depth, Nat.sub_add_cancel (show 1 ≤ n by omega)] using
    Nat.clog_two_succ_eq_log2 (n := n - 1) (by omega)

/-- A bound in terms of the unshifted floor logarithm, including the empty input. -/
theorem depth_le_log2 (n : Nat) : depth n ≤ n.log2 + 1 := by
  by_cases hn : n = 0
  · simp [hn]
  exact (Nat.clog_mono_right 2 (Nat.le_succ n)).trans_eq (Nat.clog_two_succ_eq_log2 hn)

/-- The larger half determines the exact height, including for odd sizes. -/
theorem depth_half_eq {n : Nat} (hn : 2 ≤ n) :
    max (depth (n / 2)) (depth (n - n / 2)) + 1 = depth n := by
  unfold depth
  rw [max_eq_right (Nat.clog_mono_right 2 (show n / 2 ≤ n - n / 2 by omega)),
    show n - n / 2 = (n - 1) / 2 + 1 by omega,
    Nat.clog_div_succ_add_one (by decide) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-- Both children fit at the same remaining depth. -/
theorem depth_half {n : Nat} (hn : 2 ≤ n) :
    max (depth (n / 2)) (depth (n - n / 2)) + 1 ≤ depth n :=
  (depth_half_eq hn).le

/-- One toll per node of a full binary tree with `n` leaves.
An empty input still pays for the base case. -/
def work (toll n : Nat) : Nat := max 1 (2 * n - 1) * toll

@[simp] theorem work_zero (toll : Nat) : work toll 0 = toll := by simp [work]

@[simp] theorem work_one (toll : Nat) : work toll 1 = toll := by simp [work]

theorem work_eq_of_pos (toll : Nat) {n : Nat} (hn : 0 < n) :
    work toll n = (2 * n - 1) * toll := by
  unfold work
  rw [max_eq_right (by omega : 1 ≤ 2 * n - 1)]

/-- Any two positive parts pay for both subtrees and the current node exactly. -/
theorem work_split_eq {n a b : Nat} (toll : Nat) (posA : 0 < a) (posB : 0 < b)
    (sum : a + b = n) : work toll a + work toll b + toll = work toll n := by
  rw [work_eq_of_pos toll posA, work_eq_of_pos toll posB,
    work_eq_of_pos toll (show 0 < n by omega), ← Nat.add_mul, ← Nat.succ_mul]
  congr 1
  omega

/-- Reserve both child budgets and the local toll without assuming balance. -/
theorem work_split {n a b : Nat} (toll : Nat) (posA : 0 < a) (posB : 0 < b)
    (sum : a + b = n) : work toll a + work toll b + toll ≤ work toll n :=
  (work_split_eq toll posA posB sum).le

/-- The work bound for the same two child sizes as `depth_half`. -/
theorem work_half (toll : Nat) {n : Nat} (hn : 2 ≤ n) :
    work toll (n / 2) + work toll (n - n / 2) + toll ≤ work toll n :=
  work_split toll (half_pos hn) (sub_half_pos hn) (Nat.add_sub_of_le (Nat.div_le_self n 2))

/-- An affine upper bound valid at every size. -/
theorem work_le (toll n : Nat) : work toll n ≤ (2 * n + 1) * toll := by
  unfold work
  exact Nat.mul_le_mul_right toll (by omega)

end Complexity.BinarySplit
