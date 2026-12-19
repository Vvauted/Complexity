/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Recurrence.BinarySplit

/-!
# Two sequential recursive calls

[Call depth](ComplexityDocs/Verification/FunctionDepth.html) ·
[Verification](ComplexityDocs/Verification.html)

Suppose a function splits five cells into two and three, processes each
part in turn and combines their results. Both calls take time. The first
returns before the second begins, so they can use the same stack space.

Import `Complexity.Computability.Recurrence.BinarySplit`. The arithmetic
uses a single `toll` that must cover the local work at each node, including
the cost of issuing calls. A leaf also gets one toll. Depth counts the
additional nested calls below this node.
-/

namespace ComplexityDocs.Verification.BinarySplit

open Complexity.BinarySplit

example (toll : Nat) :
    work toll 0 = toll ∧ work toll 1 = toll ∧ depth 0 = 0 ∧ depth 1 = 0 := by
  simp

example (toll : Nat) : work toll 2 + work toll 3 + toll = 9 * toll := by
  calc
    _ = work toll 5 := work_split_eq toll (by decide) (by decide) (by decide)
    _ = 9 * toll := work_eq_of_pos toll (by decide : 0 < 5)

example : depth 2 = 1 ∧ depth 3 = 2 ∧ depth 5 = 3 := by decide

/-!
## Applying the bounds

The recursive branch starts at size two. Use `half_lt` and `sub_half_lt`
for termination before choosing a budget. The larger part includes any
leftover cell.
-/

example {n : Nat} (hn : 2 ≤ n) : n / 2 < n ∧ n - n / 2 < n :=
  ⟨half_lt hn, sub_half_lt hn⟩

/-!
Given the two child bounds and a bound on the remaining instructions,
add all three charges. For nesting, take the maximum and add one.
The execution proof supplies these bounds for the actual children and
justifies reuse of the stack region.
-/

example {n toll left right localCost : Nat} (hn : 2 ≤ n)
    (hl : left ≤ work toll (n / 2)) (hr : right ≤ work toll (n - n / 2))
    (cost : localCost ≤ toll) :
    left + right + localCost ≤ (2 * n + 1) * toll :=
  (Nat.add_le_add (Nat.add_le_add hl hr) cost).trans
    ((work_half toll hn).trans (work_le toll n))

example {n left right : Nat} (hn : 2 ≤ n)
    (hl : left ≤ depth (n / 2)) (hr : right ≤ depth (n - n / 2)) :
    max left right + 1 ≤ n.log2 + 1 := by
  have bound := (depth_half hn).trans (depth_le_log2 n)
  omega

/-!
## What can go wrong

Splitting six cells into one and five preserves the work budget. The
larger child alone needs three levels, leaving no room for its incoming
call within the three levels available for a balanced split.
-/

example (toll : Nat) : work toll 1 + work toll 5 + toll = work toll 6 :=
  work_split_eq toll (by decide) (by decide) (by decide)

example : ¬ max (depth 1) (depth 5) + 1 ≤ depth 6 := by decide

/-!
Allowing an empty child leaves the other child at the original size.
This happens at size one if we try to split again. Neither the depth
bound nor a positive work budget can pay for that step.
-/

example : ¬ 1 - 1 / 2 < (1 : Nat) := by decide

example (n : Nat) : ¬ max (depth 0) (depth n) + 1 ≤ depth n := by simp

example (n toll : Nat) (positive : 0 < toll) :
    ¬ work toll 0 + work toll n + toll ≤ work toll n := by
  rw [work_zero]
  omega

end ComplexityDocs.Verification.BinarySplit
