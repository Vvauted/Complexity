/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.CertifiedFold

/-!
# A unary fold with a stopping condition

Each step removes one item above a fixed limit. The source steps certify
the retained size. The observer uses the child's certificate to identify
the boundary reached by a nonempty sequence of removals.
-/

namespace Complexity.Language.Examples.CertifiedFold

/-- Starting size, retained size and number of removals. -/
inductive Trim (limit : Nat) : Nat → Nat → Nat → Prop where
  | stop {n} (small : n ≤ limit) : Trim limit n n 0
  | drop {n kept count} (large : limit ≤ n) (child : Trim limit n kept count) :
      Trim limit (n + 1) kept (count + 1)

variable {limit n kept count : Nat}

private theorem stopSize (limit : Nat) {n : Nat} (small : n ≤ limit) :
    n = min n limit :=
  (Nat.min_eq_left small).symm

private theorem dropSize (limit : Nat) {n kept _count : Nat} (large : limit ≤ n)
    (child : kept = min n limit) : kept = min (n + 1) limit := by
  rw [Nat.min_eq_right (Nat.le.step large), child, Nat.min_eq_right large]

/-- Every item is accounted for. Removing even one reaches the limit exactly. -/
theorem Trim.account (run : Trim limit n kept count) :
    kept = min n limit ∧ n = kept + count ∧ (count = 0 ∨ kept = limit) := by
  have fold := certified_fold% (Trim limit) returning (fun n kept _ => kept = min n limit)
    using [stopSize limit, @dropSize limit]
  refine fold run (fun n kept count => n = kept + count ∧ (count = 0 ∨ kept = limit)) ?_ ?_
  · intro n _
    exact ⟨rfl, .inl rfl⟩
  · intro n kept count large child ih
    exact ⟨congrArg Nat.succ ih.1, .inr (child.trans (Nat.min_eq_right large))⟩

-- Omitting a source case or its comparison premise must fail before folding.
example (run : Trim limit n kept count) : kept ≤ limit := by
  fail_if_success
    have bad := certified_fold% (Trim limit) returning (fun n kept _ => kept = min n limit)
      using [stopSize limit]
  fail_if_success
    have bad := certified_fold% (Trim limit) returning (fun n kept _ => kept = min n limit)
      using [stopSize limit, fun {_ _ _} child => child]
  rw [run.account.1]
  exact Nat.min_le_right _ _

-- Even a definitionally trivial field can mention the recursive proof.
-- A certificate cannot replace that proof in the original field type.
private def Mentions {p : Prop} (_ : p) : Prop := True

private inductive Dependent : Nat → Prop where
  | start : Dependent 0
  | next {n} (child : Dependent n) (same : Mentions child) : Dependent (n + 1)

/-- error: a later field depends on recursive proof 'child' -/
#guard_msgs in
#check certified_fold% Dependent returning (fun _ => True)
  using [True.intro, fun {_} _ _ => True.intro]

end Complexity.Language.Examples.CertifiedFold
