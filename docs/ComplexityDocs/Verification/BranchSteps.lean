/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Tactic.BranchSteps
import Examples.Language.PeakCompiled

/-!
# Use both halves of a recursive search

[Branch induction](ComplexityDocs/Verification/BranchInduction.html) ·
[Binary splits](ComplexityDocs/Verification/BinarySplit.html)

`Divide.peak` finds a maximum in a borrowed buffer. An interval of
length five leads to calls of lengths two and three. The second starts
two cells later. Both proofs below need to know that each child is
nonempty and ends inside the buffer.

Induct on length. Keep the starting index inside the predicate so that
the second hypothesis can run at a new address. First prove strict
descent for each child and retain just those two hypotheses.
-/

namespace ComplexityDocs.Verification.BranchSteps

open Complexity.Language Complexity.Language.Examples.Peak
open Complexity.BinarySplit Ram.LanguageCompiler

private def halves := branch_induction (n : Nat) =>
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases two : 2 ≤ n
    · have left := ih (n / 2) (half_lt two)
      have right := ih (n - n / 2) (sub_half_lt two)
      clear ih
      branch_case divide
    · clear ih
      branch_case leaf

/-!
## Attach facts to the calls

`start` maps the parent's starting index to the child's. Parent and child
lengths occur as separate arguments of the relation. The guard `2 ≤ n`
is available in the divide case and supplies both transition proofs.
-/

private structure Subinterval (parent len : Nat) (start : Nat → Nat) : Prop where
  positive : 0 < len
  within : ∀ {lo size : Nat}, lo + parent ≤ size → start lo + len ≤ size

private theorem firstHalf (n : Nat) (two : 2 ≤ n) : Subinterval n (n / 2) id := by
  refine ⟨half_pos two, ?_⟩
  intro lo size bound
  change lo + n / 2 ≤ size
  omega

private theorem secondHalf (n : Nat) (two : 2 ≤ n) :
    Subinterval n (n - n / 2) (fun lo => lo + n / 2) := by
  refine ⟨sub_half_pos two, ?_⟩
  intro lo size bound
  omega

private def byHalves := branch_steps% halves using [firstHalf, secondHalf]
  deriving [Subinterval.positive]

/-!
## Recover the source result

The original handler gets `n`, the guard and two induction hypotheses.
It now also gets the first transition and its positivity proof, followed
by the second transition and its positivity proof.

For a nonempty interval we find a cell that supplies the returned value.
The first call preserves the heap needed for the second call. The final
comparison chooses the witness. This proof needs no resource bound.
-/

variable {xs : Buffer .nat} {h : Heap} {a : Array Nat}

private theorem returnedCell (obs : xs.Contents h a) (n : Nat) :
    ∀ lo (bound : lo + n ≤ a.size), 0 < n →
      ∃ i, lo ≤ i ∧ ∃ hi : i < lo + n,
        Divide.peak xs lo n h = Part.some (.ok (getElem a i (hi.trans_le bound)), h) := by
  induction n using byHalves with
  | leaf n small =>
    intro lo bound pos
    have : n = 1 := by omega
    subst n
    refine ⟨lo, le_rfl, Nat.lt_succ_self _, ?_⟩
    rw [Divide.peak_eq]
    simp [source_eval, obs.read (index := lo) bound]
  | divide n two left right first leftPos second rightPos =>
    intro lo bound _
    obtain ⟨i, lowI, highI, runI⟩ := left lo (first.within bound) leftPos
    obtain ⟨j, lowJ, highJ, runJ⟩ := right (lo + n / 2) (second.within bound) rightPos
    have hi : i < a.size := by omega
    have hj : j < a.size := by omega
    have nz : n ≠ 0 := by omega
    have ne : n ≠ 1 := by omega
    by_cases greater : a[i] < a[j]
    · refine ⟨j, by omega, by omega, ?_⟩
      rw [Divide.peak_eq]
      simp [source_eval, nz, ne, show n.div 2 = n / 2 from rfl, runI, runJ, greater]
    · refine ⟨i, lowI, by omega, ?_⟩
      rw [Divide.peak_eq]
      simp [source_eval, nz, ne, show n.div 2 = n / 2 from rfl, runI, runJ, greater]

/-!
## Bound the same body

The second motive includes the empty interval. It uses the original
measured layer of `Divide.peak`, including the stack bound `depth n`
and unchanged cursor. The same two end bounds admit the recursive calls.
Their positive lengths now justify adding both work budgets and one
local toll. Word ranges and the local price proof remain explicit.
-/

private theorem measuredInterval {w limit cursor : Nat} (obs : xs.Contents h a)
    (width : 2 < 2 ^ w) (fits : xs.length < 2 ^ w)
    (small : ∀ i (hi : i < a.size), a[i] < 2 ^ w) (n : Nat) :
    ∀ lo, lo + n ≤ a.size → Run w limit cursor xs h lo n (work toll n) := by
  induction n using byHalves with
  | leaf n smallCase =>
    intro lo bound
    have cost : work toll n = toll := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    rw [cost]
    exact (layer 0 0).property width obs bound fits small (fun two => False.elim (smallCase two))
  | divide n two left right first leftPos second rightPos =>
    intro lo bound
    refine ArenaReturns.mono
      ((layer (work toll (n / 2)) (work toll (n - n / 2))).property
        width obs bound fits small ?_) ((layer_le _ _).trans ?_)
    · exact fun _ => ⟨left lo (first.within bound), right (lo + n / 2) (second.within bound)⟩
    · exact work_split toll leftPos rightPos (Nat.add_sub_of_le (Nat.div_le_self n 2))

/-!
## Which evidence is missing?

The first rule cannot cover the second hypothesis. Also, advancing by
the larger child's own length works for even sizes but skips a cell
on a size-five interval. The divide guard gives no parity proof.
-/

private theorem evenSecond (n : Nat) (two : 2 ≤ n) (even : n % 2 = 0) :
    Subinterval n (n - n / 2) (fun lo => lo + (n - n / 2)) := by
  refine ⟨sub_half_pos two, ?_⟩
  intro lo size bound
  omega

#guard_msgs (drop info) in
#check_failure branch_steps% halves using [firstHalf]

#guard_msgs (drop info) in
#check_failure branch_steps% halves using [firstHalf, evenSecond]

end ComplexityDocs.Verification.BranchSteps
