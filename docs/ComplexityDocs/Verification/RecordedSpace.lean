/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferSeries
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Space
import Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation

/-!
# Space for a recorded sequence of updates

Each invocation of `Ops.lower` reads a cell, returns its previous value and
keeps the smaller of that value and the offer. Requests may revisit a cell.
We count distinct physical words touched by the preloaded calls, including
stack accesses. Host preparation and scheduling are outside the union.

When building the history with `lower_history_within`, keep its second
component and use `history.heapAccesses_card_le kept` directly.

A supplied history can lack those depth proofs. Pick the call that touched
a given address and apply the existing budget at its recorded entry.
`below_of_run` connects the resulting depth proof to the recorded runner
equation, so the address bound applies to the original history.
-/

namespace ComplexityDocs.Verification.RecordedSpace

open Complexity.Language Complexity.Language.Examples.Offer Ram.LanguageCompiler

variable {w limit count : Nat} {placement : Nat → Ram.Word w}
    {xs : Buffer .nat} {indices offers : Nat → Nat} {initial : Array Nat}
    {heap : Heap} {entry : Ram.Source.State w}
    (history : (lowerSeries xs indices offers).History limit placement count initial heap entry)

/-- The stack starts at the common heap limit. Depth zero still uses one frame. -/
theorem lower_space
    (capacity : FunctionCapacity Ops.program Ops.lowerId w 0 limit)
    (fits : ∀ i, i < count → offers i < 2 ^ w) :
    history.heapAccesses.card ≤ limit + (0 + 1) * Ram.ABI.frameSize (programControl Ops.program) := by
  suffices below : ∀ a ∈ history.heapAccesses,
      a.toNat < limit + (0 + 1) * Ram.ABI.frameSize (programControl Ops.program) by
    have cover := Ram.subset_initialSegment_of_lt below
    -- The full workspace bound alone cannot justify dropping the frame.
    fail_if_success
      have : history.heapAccesses.card ≤ limit := by
        ram_footprint [cover] within Ram.initialSegment w limit
    exact (Finset.card_le_card cover).trans (Ram.initialSegment_card_le _ _)
  intro a member
  obtain ⟨i, hi, touched⟩ := history.mem_heapAccesses_iff.mp member
  -- The recorded update supplies the legal index in the current array.
  have observed : xs.Contents (history.heaps i) (history.models i) := history.valid i hi.le
  have index : indices i < (history.models i).size := (history.post i hi).index_lt
  have launch : FunctionLaunch Ops.program Ops.lowerId 0 limit placement
      (Ops.lower_args xs (indices i) (offers i)) (history.heaps i) (history.entries i) := by
    ram_launch capacity, (history.memory i hi.le) using [fits i hi]
  obtain ⟨_, _, _, within⟩ :=
    lowerBudget.execute_within launch (lower_total (history.models i)) ⟨observed, index⟩
  exact within.below_of_run (history.call i hi).run touched

/-- No preloaded calls means no accesses, even with a nonempty input. -/
theorem empty_prefix : (history.take (Nat.zero_le count)).heapAccesses = ∅ := by
  simp [CallSeries.History.heapAccesses]

/- Vary one coordinate at a time. The equation describes the actual start
and recorded duration. Only membership with both coordinates agrees. -/
example (i : Nat) (hi : i < count) (within : (history.call i hi).Within 0)
    (a : Ram.Word w) (touched : a ∈ (history.call i hi).heapAccesses)
    (_later : a ∈ Ram.heapAccesses (lowerCode Ops.program Ops.lowerId)
      (history.call i hi).result.steps
      (Ram.LocalCompiler.Function.start (programControl Ops.program) limit
        (envWords placement (Ops.lower_args xs (indices i) (offers i))) (history.entries (i + 1))))
    (_longer : a ∈ Ram.heapAccesses (lowerCode Ops.program Ops.lowerId)
      ((history.call i hi).result.steps + 1)
      (Ram.LocalCompiler.Function.start (programControl Ops.program) limit
        (envWords placement (Ops.lower_args xs (indices i) (offers i))) (history.entries i))) :
    a.toNat < limit + (0 + 1) * Ram.ABI.frameSize (programControl Ops.program) := by
  have run := (history.call i hi).run
  fail_if_success exact within.below_of_run run _later
  fail_if_success exact within.below_of_run run _longer
  exact within.below_of_run run touched

end ComplexityDocs.Verification.RecordedSpace
