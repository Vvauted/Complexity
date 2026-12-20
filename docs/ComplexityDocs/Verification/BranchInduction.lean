/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Tactic.BranchInduction
/-!
# Sharing a proof by induction

Use a recursive definition's `.induct_unfolding` when it already exposes
the cases and equations you need. Here the split belongs to the proofs.
A periodic sequence and division both let us step back by a positive
stride. Neither proof needs a new recursive definition.

Write the split once with an arbitrary predicate as the goal. Prove
descent before naming the step. Each `branch_case` turns its local context
into arguments of a handler. Clear unused hypotheses and avoid duplicate
local facts if you do not want them passed to every consumer.

For a nested structural descent, `.brecOn` gives a package of
hypotheses for the known children. The `splayInduction` example in
`Examples.Language.Splay.Descent` selects a grandchild by stating
`motive x` and using `solve_by_elim only [below, PProd.fst, PProd.snd]`.
The restricted search only sees that package and its projections.
Clear the package after selection so each handler receives the intended
hypothesis. For a deeper known shape, unpack the visible pairs first.
An unknown subtree still needs its own case distinction.
-/

namespace ComplexityDocs.Verification.BranchInduction

/-- Check the first block directly, then use the result one stride back. -/
def byStride (d : Nat) (hd : 0 < d) := branch_induction (n : Nat) =>
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < d
    · clear ih
      branch_case initial
    · specialize ih (n - d) (Nat.sub_lt (Nat.lt_of_lt_of_le hd (Nat.le_of_not_lt h)) hd)
      branch_case step

/-- A bound on the first period holds everywhere. -/
theorem periodicBound (f : Nat → Nat) (d limit : Nat) (hd : 0 < d)
    (period : ∀ i, f (i + d) = f i) (bound : ∀ i, i < d → f i ≤ limit)
    (n : Nat) : f n ≤ limit := by
  induction n using byStride d hd with
  | initial i h => exact bound i h
  | step i h ih =>
    have eq := period (i - d)
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)] at eq
    rw [eq]
    exact ih

/-! Keep `m` inside the predicate. The step needs the hypothesis at
`m - d`, even though the conclusion compares against `m`. -/

example (d : Nat) (hd : 0 < d) (n : Nat) : ∀ m, n ≤ m → n / d ≤ m / d := by
  induction n using byStride d hd with
  | initial i h =>
    intro m _
    rw [Nat.div_eq_of_lt h]
    exact Nat.zero_le _
  | step i h ih =>
    intro m him
    have hi := Nat.le_of_not_lt h
    rw [Nat.div_eq_sub_div hd hi, Nat.div_eq_sub_div hd (Nat.le_trans hi him)]
    exact Nat.succ_le_succ (ih (m - d) (Nat.sub_le_sub_right him d))

/-! ## Rejected branches

Each handler needs a distinct name. A proof of `n < n` cannot be
deferred to a handler, since it does not establish the predicate.
-/

/-- error: duplicate branch 'same' -/
#guard_msgs in
example := branch_induction (b : Bool) =>
  cases b <;> branch_case same

/-- error: expected the induction motive at one input -/
#guard_msgs in
example := branch_induction (n : Nat) =>
  induction n using Nat.strongRecOn with
  | ind i ih =>
    specialize ih i (by branch_case bad)
    branch_case step

end ComplexityDocs.Verification.BranchInduction
