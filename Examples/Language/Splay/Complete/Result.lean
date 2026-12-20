/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Complete.Numbering
import Examples.Language.Splay.Complete.Storage
import Examples.Language.Splay.Complete.Execution
import Examples.Language.Splay.Complete.Semantics
import Examples.Language.Splay.Complete.Space

/-!
# Splay lookups from an ordinary binary search tree

The host prepares the three columns, supplies each query and schedules the
preloaded calls. Their instruction counts include entry, return and halt.
Only the initial state is prepared afresh. Each later call resumes from
the previous halted state.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

/-- Read the key addressed by the actual return word. Identifier zero denotes
an empty tree. A present key may itself be zero. -/
def returnedKey {w : Nat} (placement : Nat → Ram.Word w) (keys : Buffer .nat)
    (target : Ram.State w) : Option Nat :=
  let id := ((Ram.LocalCompiler.Function.returnedValues 1 target).map (·.toNat))[0]?.getD 0
  if id = 0 then none
  else some (target.mem (Ram.arrayAddr (bufferRef placement keys).base id)).toNat

/-- A decoded answer equals the query exactly on hits. On misses the word
still identifies the last visited node, as recorded by `Answers.last`. -/
theorem returnedKey_eq_query {w limit count : Nat} {placement : Nat → Ram.Word w}
    {key queries : Nat → Nat} {keys left right : Buffer .nat} {initial : Tree Nat}
    {h : Heap} {entry : Ram.Source.State w}
    {history : SplayRunHistory limit placement key keys left right queries count initial h entry}
    (a : Answers history) (i : Nat) (hi : i < count) :
    returnedKey placement keys (history.targets i) = some (queries i) ↔
      queries i ∈ initial.inorder.map key := by
  rw [← a.hit i hi]
  unfold returnedKey
  rw [a.returned i hi]
  by_cases hz : root (history.trees (i + 1)) = 0
  · rw [hz]
    simp
  · simp [-root, hz, a.keyAt i hi hz]

/-- For any strictly ordered input, one numbering and width threshold suffice
for every wider machine. The answers, telescoping and uniform instruction
bounds, and distinct physical addresses all refer to the same invocations.
The capacity estimate also covers unused space in the reserved columns. -/
theorem splay_tree (t : Tree Nat) (qs : List Nat) (ordered : t.inorder.Pairwise (· < ·)) :
    ∃ (initial : Tree Nat) (key : Nat → Nat) (width : Nat),
      initial.numNodes = t.numNodes ∧ initial.inorder.map key = t.inorder ∧
      initial.inorder.Nodup ∧
      (∀ id ∈ initial.inorder, 0 < id ∧ id ≤ initial.numNodes) ∧
      initial.map key = t ∧ width = sufficient initial key qs ∧
      ∀ w ≥ width, ∃ (keys left right : Buffer .nat) (h : Heap) (limit : Nat)
          (placement : Nat → Ram.Word w) (entry : Ram.Source.State w)
          (history : SplayRunHistory limit placement key keys left right
            (fun i => qs[i]?.getD 0) qs.length initial h entry),
        Input key keys left right initial h ∧ HeapRep placement limit h entry ∧
        keys.length = initial.numNodes + 1 ∧ left.length = initial.numNodes + 1 ∧
        right.length = initial.numNodes + 1 ∧
        FunctionCapacity Implementation.program Implementation.splayId w
          (initial.numNodes / 2) limit ∧
        (∀ i, i < qs.length → qs[i]?.getD 0 < 2 ^ w) ∧
        Answers history ∧
        (∀ i, i ≤ qs.length → (history.trees i).inorder.map key = t.inorder ∧
          ((history.trees i).inorder.map key).Pairwise (· < ·)) ∧
        (∀ i, i < qs.length →
          (returnedKey placement keys (history.targets i) = some (qs[i]?.getD 0) ↔
            qs[i]?.getD 0 ∈ t.inorder)) ∧
        ((∑ i ∈ Finset.range qs.length, history.steps i : Nat) : ℝ) +
            (splayInstructionFactor : ℝ) * potential (history.trees qs.length) ≤
          (splayInstructionFactor : ℝ) * ((qs.length : ℝ) *
            (3 * Real.logb 2 ((t.numNodes + 1 : Nat) : ℝ) + 2) + potential initial) ∧
        ((∑ i ∈ Finset.range qs.length, history.steps i : Nat) : ℝ) ≤
          (splayInstructionFactor : ℝ) * ((qs.length : ℝ) *
            (3 * Real.logb 2 ((t.numNodes + 1 : Nat) : ℝ) + 2) +
            (t.numNodes : ℝ) * Real.logb 2 ((t.numNodes + 1 : Nat) : ℝ)) ∧
        limit ≤ 4 * (initial.numNodes + 1) ∧
        (accesses history).card ≤ splaySequenceCapacity limit t.numNodes ∧
        (accesses history).card ≤ (t.numNodes + 1) *
          (4 + Ram.ABI.frameSize (programControl Implementation.program)) ∧
        splaySequenceCapacity limit t.numNodes ≤ (t.numNodes + 1) *
          (4 + Ram.ABI.frameSize (programControl Implementation.program)) := by
  obtain ⟨initial, key, size, inorder, unique, dense, shape⟩ := number t
  refine ⟨initial, key, sufficient initial key qs, size, inorder, unique, dense, shape, rfl, ?_⟩
  intro w wide
  obtain ⟨keys, left, right, h, limit, placement, entry, input, memory, kl, ll, rl,
      capacity, kf, lf, rf, qf, small⟩ := prepared initial key qs unique dense wide
  obtain ⟨history, uniform, telescoping⟩ :=
    run key keys left right (fun i => qs[i]?.getD 0) qs.length initial input capacity
      kf lf rf qf entry memory
  have a := answers history (by rwa [inorder])
  have space := accesses_card_le history input capacity kf lf rf qf
  rw [size] at uniform telescoping space
  have linear : splaySequenceCapacity limit t.numNodes ≤ (t.numNodes + 1) *
      (4 + Ram.ABI.frameSize (programControl Implementation.program)) := by
    rw [size, Nat.mul_comm 4] at small
    rw [splaySequenceCapacity, Nat.mul_add]
    exact Nat.add_le_add small (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_self _ _)))
  refine ⟨keys, left, right, h, limit, placement, entry, history, input, memory, kl, ll, rl,
    capacity, qf, a, ?_, ?_, telescoping, uniform, small, space, space.trans linear, linear⟩
  · intro i hi
    exact ⟨by rw [history.inorder i hi, inorder], a.ordered i hi⟩
  · intro i hi
    rw [← inorder]
    exact returnedKey_eq_query a i hi

end Complexity.Language.Examples.Splay.Complete
