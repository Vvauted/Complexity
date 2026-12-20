/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Sequence

/-!
# Individual and focus-sensitive costs of recorded splay invocations

The history supplies the instruction counts and rotation traces for the same
calls. A successful search moves the matching key to the root, so an immediate
repeat pays only the depth-zero bound. The potential estimates retain the
rank of the original subtree selected at each search, including on misses.
-/

namespace Complexity.Language.Examples.Splay.Complete

open Ram.LanguageCompiler

variable {w heapLimit count : Nat} {placement : Nat → Ram.Word w}
    {key queries : Nat → Nat} {keys left right : Buffer .nat}
    {initialTree : Tree Nat} {initialHeap : Heap} {initialEntry : Ram.Source.State w}
    (history : SplayRunHistory heapLimit placement key keys left right queries count
      initialTree initialHeap initialEntry)

/-- Every recorded call has a linear worst-case bound in the original node count. -/
theorem steps_le_linear (i : Nat) (hi : i < count) :
    history.steps i ≤ splayInstructionFactor * (initialTree.numNodes + 1) := by
  have depth := searchDepth_le_numNodes key (queries i) (history.trees i)
  rw [Tree.numNodes_eq_of_inorder_eq (history.inorder i hi.le)] at depth
  exact (history.instruction_bound i hi).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ depth))

/-- A hit followed immediately by the same query incurs at most one instruction
factor on the second call. Membership is tested against the preserved keys. -/
theorem steps_le_of_repeat_hit (ordered : (initialTree.inorder.map key).Pairwise (· < ·))
    (i : Nat) (hi : i + 1 < count) (same : queries (i + 1) = queries i)
    (hit : queries i ∈ initialTree.inorder.map key) :
    history.steps (i + 1) ≤ splayInstructionFactor := by
  have prev : i < count := Nat.lt_of_succ_lt hi
  rw [← history.inorder i prev.le] at ordered hit
  have found := searchFocus_root_of_mem key (queries i) (history.trees i) ordered hit
  rw [← (history.trace i prev).root_eq] at found
  have bound := history.instruction_bound (i + 1) hi
  rw [same] at bound
  generalize history.trees (i + 1) = nextTree at found bound
  cases nextTree with
  | nil => simp at found
  | node x l r =>
    have eq : key x = queries i := Option.some.inj found
    rwa [searchDepth_of_eq key (queries i) x l r eq, Nat.zero_add, Nat.mul_one] at bound

/-- Charge a call for the difference between the whole tree's rank and the
selected subtree's rank, retaining the actual change in potential. -/
theorem steps_add_potential_le_of_focus (i : Nat) (hi : i < count) :
    (history.steps i : ℝ) + (splayInstructionFactor : ℝ) * potential (history.trees (i + 1)) ≤
      (splayInstructionFactor : ℝ) *
        (3 * (rank (history.trees i) - rank (searchFocus key (queries i) (history.trees i))) + 2) +
      (splayInstructionFactor : ℝ) * potential (history.trees i) := by
  have access := mul_le_mul_of_nonneg_left (history.trace i hi).access
    (Nat.cast_nonneg splayInstructionFactor : (0 : ℝ) ≤ splayInstructionFactor)
  have cost : (history.steps i : ℝ) ≤ (splayInstructionFactor : ℝ) *
      ((searchDepth key (queries i) (history.trees i) : ℝ) + 1) := by
    exact_mod_cast history.instruction_bound i hi
  linarith only [access, cost]

/-- Sum the focus-sensitive charges over any prefix, including the empty prefix. -/
theorem sum_steps_add_potential_le_of_focus (m : Nat) (hm : m ≤ count) :
    (∑ i ∈ Finset.range m, (history.steps i : ℝ)) +
        (splayInstructionFactor : ℝ) * potential (history.trees m) ≤
      (∑ i ∈ Finset.range m, (splayInstructionFactor : ℝ) *
        (3 * (rank (history.trees i) - rank (searchFocus key (queries i) (history.trees i))) + 2)) +
      (splayInstructionFactor : ℝ) * potential initialTree := by
  have total := Finset.sum_range_add_potential_le (n := m)
    (cost := fun i => (history.steps i : ℝ))
    (charge := fun i => (splayInstructionFactor : ℝ) *
      (3 * (rank (history.trees i) - rank (searchFocus key (queries i) (history.trees i))) + 2))
    (potential := fun i => (splayInstructionFactor : ℝ) * potential (history.trees i))
    (fun i hi => steps_add_potential_le_of_focus history i (hi.trans_le hm))
  simpa only [history.initial_tree] using total

end Complexity.Language.Examples.Splay.Complete
