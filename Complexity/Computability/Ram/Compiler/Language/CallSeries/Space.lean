/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallSeries
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution.Space

/-!
# Physical words touched by a linked call history

Choose `fun _ _ _ _ result => result.Within depth` as the extra predicate of
`CallSeries.AdvancesWith`. If `history` and `kept` come from `exists_history_with`,
`history.heapAccesses_card_le kept` bounds the whole series. For a prefix
`le : n ≤ count`, use `(history.take le).heapAccesses_card_le
  (fun i hi => kept i (Nat.lt_of_lt_of_le hi le))`.

The union counts a reused address only once. It excludes host preparation
and does not assert that touched storage remains live.
-/

namespace Ram.LanguageCompiler.CallSeries.History

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {α : Type} {plan : CallSeries program fn α}
    {w limit count depth : Nat} {placement : Nat → Word w} {initial : α}
    {heap : Heap} {entry : Source.State w}
    (history : plan.History limit placement count initial heap entry)

/-- The actual calls below the history length, using their own arguments,
entry states and elapsed instructions. -/
def heapAccesses : Finset (Word w) :=
  (Finset.range count).biUnion fun i =>
    Ram.heapAccesses (lowerCode program fn) (history.steps i)
      (LocalCompiler.Function.start (programControl program) limit
        (envWords placement (plan.args i (history.models i))) (history.entries i))

/-- Membership exposes the same indexed outcome as the retained evidence. -/
theorem mem_heapAccesses_iff {address : Word w} :
    address ∈ history.heapAccesses ↔
      ∃ i, ∃ hi : i < count, address ∈ (history.call i hi).heapAccesses := by
  constructor
  · intro member
    obtain ⟨i, hi, touched⟩ := Finset.mem_biUnion.mp member
    have lt := Finset.mem_range.mp hi
    refine ⟨i, lt, ?_⟩
    rw [FunctionExecution.heapAccesses, history.steps_eq i lt]
    exact touched
  · rintro ⟨i, hi, touched⟩
    rw [FunctionExecution.heapAccesses, history.steps_eq i hi] at touched
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, touched⟩

/-- Every prefix uses only words touched by the full history. -/
theorem heapAccesses_take_subset {n : Nat} (le : n ≤ count) :
    (history.take le).heapAccesses ⊆ history.heapAccesses := by
  intro address member
  obtain ⟨i, hi, touched⟩ := (history.take le).mem_heapAccesses_iff.mp member
  exact history.mem_heapAccesses_iff.mpr ⟨i, Nat.lt_of_lt_of_le hi le, touched⟩

/-- All calls use the same physical address interval at a common depth. -/
theorem heapAccesses_below (kept : ∀ i hi, (history.call i hi).Within depth)
    {address : Word w} (member : address ∈ history.heapAccesses) :
    address.toNat < limit + (depth + 1) * ABI.frameSize (programControl program) := by
  obtain ⟨i, hi, touched⟩ := history.mem_heapAccesses_iff.mp member
  exact (kept i hi).heapAccesses_below touched

/-- The number of distinct words is bounded independently of the call count. -/
theorem heapAccesses_card_le (kept : ∀ i hi, (history.call i hi).Within depth) :
    history.heapAccesses.card ≤ limit + (depth + 1) * ABI.frameSize (programControl program) := by
  simpa only [Finset.card_range] using
    (Finset.card_le_card_of_injOn (s := history.heapAccesses)
      (t := Finset.range (limit + (depth + 1) * ABI.frameSize (programControl program)))
      BitVec.toNat
      (fun _ member => Finset.mem_range.mpr (history.heapAccesses_below kept member))
      (fun _ _ _ _ same => BitVec.toNat_inj.mp same))

end Ram.LanguageCompiler.CallSeries.History
