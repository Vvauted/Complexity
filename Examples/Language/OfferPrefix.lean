/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferSeries
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Amortized
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Frame
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Space

/-!
# Observing a prefix of array updates

The update indices may repeat. The value of any cell is the minimum
of its initial value and all offers made there. A view outside the
prefix's write set keeps its original observation, even when the two
views overlap elsewhere. Both the frame and the instruction sum use
the same halted invocations.
-/

namespace Complexity.Language.Examples.Offer

open Ram.LanguageCompiler

variable {w limit count : Nat} {placement : Nat → Ram.Word w}
    {xs : Buffer .nat} {indices offers : Nat → Nat} {initial : Array Nat}
    {heap : Heap} {entry : Ram.Source.State w}
    (history : (lowerSeries xs indices offers).History limit placement count initial heap entry)

/-- Mathematical offers directed to one index, in chronological order. -/
def bestAt (indices offers : Nat → Nat) (index start : Nat) : Nat → Nat
  | 0 => start
  | n + 1 => let old := bestAt indices offers index start n
             if indices n = index then min old (offers n) else old

/-- Observe a cell after any prefix, including the empty prefix.
No distinctness condition on the update positions is needed. -/
theorem lower_read {n j : Nat} (le : n ≤ count) (inBounds : j < initial.size) :
    (history.heaps n).read xs j = .ok (bestAt indices offers j initial[j] n) := by
  induction n with
  | zero =>
    have contents : xs.Contents (history.heaps 0) (history.models 0) := history.valid 0 le
    rw [history.initial_model] at contents
    exact contents.read inBounds
  | succ n ih =>
    have earlier := ih (Nat.le_of_succ_le le)
    have op := history.post n le
    have update := op.update
    rw [bestAt]
    split
    · rename_i hit
      subst j
      have old := Except.ok.inj ((update.before.read op.index_lt).symm.trans earlier)
      rw [update.read, op.old_eq, old]
    · rename_i miss
      exact (update.read_eq_of_ne (Ne.symm miss)).trans earlier

/-- Only the requested prefix contributes to the count and the frame. -/
theorem lower_prefix {n : Nat} (le : n ≤ count) :
    (∑ i ∈ Finset.range n, history.steps i) ≤ n * lowerBudget.steps ∧
    Heap.PreservesOutside (⋃ i < n, {(xs.object, xs.offset + indices i)}) heap (history.heaps n) := by
  let part := history.take le
  constructor
  · exact part.sum_steps_add_potential_le_mul (fun _ => 0) lowerBudget.steps
      (fun i hi => (part.post i hi).steps_le)
  · exact part.frame (fun i => {(xs.object, xs.offset + indices i)})
      (fun i hi => (part.post i hi).update.frame)

/-- With the evidence from `lower_history_within`, the physical words touched
by any prefix fit in the heap and one reusable frame. Repeated offers to the
same cell still satisfy `lower_repeat` on this very history. -/
theorem lower_prefix_space (kept : ∀ i hi, (history.call i hi).Within 0)
    {n : Nat} (le : n ≤ count) :
    (history.take le).heapAccesses.card ≤
      limit + Ram.ABI.frameSize (programControl Ops.program) := by
  simpa only [Nat.one_mul] using (history.take le).heapAccesses_card_le
    (depth := 0) (fun i hi => kept i (Nat.lt_of_lt_of_le hi le))

/-- Only the actual positions touched before the observation matter. -/
theorem lower_miss {n : Nat} (le : n ≤ count) {ys : Buffer .nat} {b : Array Nat}
    (seen : ys.Contents heap b)
    (miss : ∀ i, i < n → ∀ j, j < ys.length →
      (ys.object, ys.offset + j) ≠ (xs.object, xs.offset + indices i)) :
    ys.Contents (history.heaps n) b :=
  (history.take le).contents (fun i => {(xs.object, xs.offset + indices i)})
    (fun i hi => ((history.take le).post i hi).update.frame) seen miss

end Complexity.Language.Examples.Offer
