/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Session.SpacePrepared.Stateful

/-!
# Bounding a prepared footprint by its counted history

A RAM instruction touches at most one heap word. A protocol supplies the
analogous bound for its own stateful preparation relation. Combining those
facts once for the complete history avoids carrying a second cardinality
invariant through a proof about adaptive requests and actual replies.
-/

namespace Ram.LanguageCompiler.Session

open Complexity.Language

universe u v
variable {ι : Type u} {δ : Type v}
variable {configuration request : List Ty} {response : Ty}
variable {session : Complexity.Language.Session configuration request response}
variable {w heapLimit : Nat}
variable {prepareSpace : δ → ι → State w heapLimit → Env request →
  State w heapLimit → δ → Nat → Finset (Word w) → Finset (Word w) → Prop}

variable {current finalMemory : State w heapLimit} {inputs : List ι}
variable {replies : List (Value response × Heap)} {finish : Value session.stateTy}
variable {steps : Nat} {seed footprint : Finset (Word w)} {finalCache : δ}

/-- A conservative bound from the already counted preparations and callbacks.
Seed inclusion alone would give no upper bound on a protocol's loader. -/
theorem StatefulPreparedSpaceRun.card_le {cache : δ} {state : Value session.stateTy}
    (run : StatefulPreparedSpaceRun session prepareSpace cache state current inputs replies
      finalCache finish finalMemory steps seed footprint)
    (loader : ∀ ⦃cache input before args after next count initial accessed⦄,
      prepareSpace cache input before args after next count initial accessed →
        accessed.card ≤ initial.card + count) :
    footprint.card ≤ seed.card + steps := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons loaded _ _ outcome _ _ ih =>
      have accesses : outcome.heapAccesses.card ≤ outcome.result.steps :=
        Ram.heapAccesses_card_le _ _ _
      have combined := (Finset.card_union_le _ _).trans (Nat.add_le_add (loader loaded) accesses)
      simpa only [Nat.add_assoc] using ih.trans (Nat.add_le_add_right combined _)

/-- The initial footprint plus all actual steps bounds physical words on this
same trace, including the initializer even when there are no preparations. -/
theorem StatefulPreparedSpaceRuns.card_le {cache : δ} {args : Env configuration}
    (run : StatefulPreparedSpaceRuns session prepareSpace cache args current inputs replies
      finalCache finish finalMemory steps seed footprint)
    (loader : ∀ ⦃cache input before args after next count initial accessed⦄,
      prepareSpace cache input before args after next count initial accessed →
        accessed.card ≤ initial.card + count) :
    footprint.card ≤ seed.card + steps := by
  obtain ⟨_, _, outcome, _, _, rest, rfl⟩ := run
  have accesses : outcome.heapAccesses.card ≤ outcome.result.steps :=
    Ram.heapAccesses_card_le _ _ _
  have combined := (Finset.card_union_le _ _).trans (Nat.add_le_add_left accesses seed.card)
  simpa only [Nat.add_assoc] using (rest.card_le loader).trans (Nat.add_le_add_right combined _)

end Ram.LanguageCompiler.Session
