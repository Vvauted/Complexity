/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferCells
import Complexity.Program.ArraySeparation
import Complexity.Program.IndexedTotal
import Complexity.Program.Syntax

/-!
# Relay on two preloaded arrays

Each array occupies its own heap object. The first update therefore leaves
the second selected cell intact, even when the two indices coincide.
-/

namespace Complexity.Language.Examples.Offer

/-- Invoke the existing two-call relay on whole arrays. -/
def relayProgram : Complexity.Program (Array Nat × Array Nat × Nat × Nat × Nat) Nat :=
  program% Ops.relay

/-- Both selected cells exist in the initial arrays. -/
def relayLegal (x : Array Nat × Array Nat × Nat × Nat × Nat) : Prop :=
  x.2.2.1 < x.1.size ∧ x.2.2.2.1 < x.2.1.size

/-- Relay returns the original value at the selected index of the second array. -/
theorem relayProgram_correct :
    relayProgram.Correct relayLegal (fun x v => x.2.1[x.2.2.2.1]? = some v) := by
  refine Complexity.Program.Correct.of_functionTotalAt
    (fun x => relay_cells (x.1.getD x.2.2.1 0) (x.2.1.getD x.2.2.2.1 0)) ?_ ?_
  · intro x legal rep
    simp only [Array.getD, legal.1, legal.2, dite_true]
    exact ⟨Buffer.Contents.read rep.1 legal.1, Buffer.Contents.read rep.2.1 legal.2⟩
  · intro x legal v _ result
    refine ⟨v, rfl, ?_⟩
    have apart := Complexity.Program.Input.arrayPair_disjoint x.1 x.2.1 x.2.2
    have different := apart.location_ne (index := x.2.2.1) (otherIndex := x.2.2.2.1)
      legal.1 legal.2
    have returned := result.1.trans (if_neg different)
    rw [returned]
    simp [Array.getD, legal.2]

example : relayProgram.Returns (#[8], #[7], 0, 0, 2) 7 := by
  obtain ⟨v, run, result⟩ :=
    relayProgram_correct (#[8], #[7], 0, 0, 2) (by unfold relayLegal; decide)
  exact (Option.some.inj (show some 7 = some v from result)) ▸ run

example : ¬ relayLegal (#[], #[7], 0, 0, 2) := by unfold relayLegal; decide

example : ¬ relayLegal (#[8], #[7], 0, 1, 2) := by unfold relayLegal; decide

end Complexity.Language.Examples.Offer
