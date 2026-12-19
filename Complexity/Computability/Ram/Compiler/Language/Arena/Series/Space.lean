/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Series

/-!
# Distinct physical words of preloaded arena calls

The run records the union of actual accesses, including temporary storage.
Repeated accesses, aliases and reused frames count once. The enclosing interval
uses the maximum admitted frame count and gives no exact depth or liveness claim.
-/

namespace Ram.LanguageCompiler.ArenaSeries.Run

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Model Request : Type} {plan : ArenaSeries program Model Request}
variable {w limit steps frames : Nat} {m : Model} {rs : List Request}
variable {current final : Session.State w limit} {accesses : Finset (Word w)}

/-- Each invocation uses the same stack base. Either side of a union fits
the interval obtained by taking the larger frame allowance. -/
theorem heapAccesses_below (run : plan.Run m current rs final steps accesses frames)
    {address : Word w} (member : address ∈ accesses) :
    address.toNat < limit + frames * ABI.frameSize (programControl program) := by
  induction run with
  | nil => simp at member
  | cons call _ ih =>
    rcases Finset.mem_union.mp member with head | tail
    · exact (call.outcome.heapAccesses_below head).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _)
    · exact (ih tail).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right _ _)) _)

private theorem card_le_of_below {words : Finset (Word w)} {bound : Nat}
    (below : ∀ address ∈ words, address.toNat < bound) : words.card ≤ bound := by
  simpa only [Finset.card_range] using
    (Finset.card_le_card_of_injOn (s := words) (t := Finset.range bound) BitVec.toNat
      (fun address member => Finset.mem_range.mpr (below address member))
      (fun _ _ _ _ same => BitVec.toNat_inj.mp same))

/-- Cumulative distinct addresses across all calls, without an initial seed. -/
theorem heapAccesses_card_le (run : plan.Run m current rs final steps accesses frames) :
    accesses.card ≤ limit + frames * ABI.frameSize (programControl program) :=
  card_le_of_below fun _ member => run.heapAccesses_below member

/-- An arbitrary initial footprint can always be charged once, even if it
extends beyond the arena. Overlap can make this estimate conservative. -/
theorem seeded_card_le (run : plan.Run m current rs final steps accesses frames)
    (seed : Finset (Word w)) :
    (seed ∪ accesses).card ≤
      seed.card + (limit + frames * ABI.frameSize (programControl program)) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left run.heapAccesses_card_le _)

/-- A seed with known address extent shares the same prefix of physical memory.
When its extent fits the workspace, `max_eq_right` removes the seed charge. -/
theorem seeded_card_le_max (run : plan.Run m current rs final steps accesses frames)
    {seed : Finset (Word w)} {extent : Nat}
    (below : ∀ address ∈ seed, address.toNat < extent) :
    (seed ∪ accesses).card ≤
      max extent (limit + frames * ABI.frameSize (programControl program)) := by
  apply card_le_of_below
  intro address member
  rcases Finset.mem_union.mp member with initial | touched
  · exact (below address initial).trans_le (le_max_left _ _)
  · exact (run.heapAccesses_below touched).trans_le (le_max_right _ _)

/-- With no requests only the seed counts, even for a large heap limit. -/
theorem seeded_nil (run : plan.Run m current [] final steps accesses frames)
    (seed : Finset (Word w)) : seed ∪ accesses = seed := by
  cases run
  exact Finset.union_empty _

end Ram.LanguageCompiler.ArenaSeries.Run
