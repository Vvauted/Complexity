/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Session.Regions
import Complexity.Computability.Ram.Compiler.Language.Session.Space

/-!
# Cumulative physical space and time from a single callback proof

The same real invocations extend the resident footprint and contribute their
complete instruction counts. A common heap prefix and the larger of the two
stack depths suffice even when the initializer and callback have different
frame requirements. The invariant can depend on the full retained memory.
-/

namespace Ram.LanguageCompiler.Session

open Complexity.Language

universe u

variable {w heapLimit H depth : Nat}

/-- The seeded prefix and both stack intervals fit one common pair of regions. -/
private theorem regions_card_le {cursor first second : Nat}
    {footprint : Finset (Word w)} (reserved : cursor ≤ H)
    (contained : footprint ⊆
      (Ram.initialSegment w cursor ∪
        (Ram.addressInterval w 0 H ∪ Ram.addressInterval w heapLimit first)) ∪
      (Ram.addressInterval w 0 H ∪ Ram.addressInterval w heapLimit second)) :
    footprint.card ≤ H + max first second := by
  have seed : Ram.initialSegment w cursor ⊆ Ram.addressInterval w 0 H := by
    intro address member
    obtain ⟨index, before, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨index,
      Finset.mem_range.mpr ((Finset.mem_range.mp before).trans_le reserved), by simp⟩
  have stack {n : Nat} (le : n ≤ max first second) :
      Ram.addressInterval w heapLimit n ⊆ Ram.addressInterval w heapLimit (max first second) := by
    intro address member
    obtain ⟨index, before, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨index,
      Finset.mem_range.mpr ((Finset.mem_range.mp before).trans_le le), rfl⟩
  have combined : footprint ⊆ Ram.addressInterval w 0 H ∪
      Ram.addressInterval w heapLimit (max first second) := by
    apply contained.trans
    exact Finset.union_subset
      (Finset.union_subset (seed.trans Finset.subset_union_left)
        (Finset.union_subset_union (Finset.Subset.refl _) (stack (Nat.le_max_left _ _))))
      (Finset.union_subset_union (Finset.Subset.refl _) (stack (Nat.le_max_right _ _)))
  exact (Finset.card_le_card combined).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Ram.addressInterval_card_le _ _ _) (Ram.addressInterval_card_le _ _ _)))

variable {ι : Type u} {configuration request : List Ty} {response : Ty}
variable {session : Complexity.Language.Session configuration request response}

variable (encode : ι → Env request)
    (invariant : Value session.stateTy → State w heapLimit → Prop)
    (admissible : ι → Prop) (budget : ι → Nat)
    (observes : ι → Value response × Heap → Prop)
    (step : ∀ (state : Value session.stateTy) (current : State w heapLimit) (input : ι),
      invariant state current →
      ArenaRep current.placement current.cursor H current.heap current.entry →
      admissible input →
      ∃ (reply : Value response) (next : Value session.stateTy),
        ∃ outcome : FunctionArenaExecution session.program session.step depth heapLimit
          current.placement (session.stepArgs state (encode input)) current.heap current.entry,
          outcome.value = session.stepValue reply next ∧
          observes input (reply, outcome.heap) ∧ invariant next (State.ofExecution outcome) ∧
          outcome.InRegions H ∧ outcome.result.steps ≤ budget input)

include step

/-- Extend any resident seed through callbacks. The small arena is threaded
separately from the user invariant, so neither address unions nor placement
transport need to appear in that invariant. Each reply observation uses its
own return heap. Use an always-true relation if only resources are needed. -/
theorem SpaceRun.exists_le_of_step
    {state : Value session.stateTy} {current : State w heapLimit}
    (initial : invariant state current)
    (arena : ArenaRep current.placement current.cursor H current.heap current.entry)
    (inputs : List ι) (legal : ∀ input ∈ inputs, admissible input) (seed : Finset (Word w)) :
    ∃ replies finish finalMemory steps footprint,
      SpaceRun session state current (inputs.map encode) replies finish finalMemory
        steps seed footprint ∧
      List.Forall₂ observes inputs replies ∧
      invariant finish finalMemory ∧
      ArenaRep finalMemory.placement finalMemory.cursor H finalMemory.heap finalMemory.entry ∧
      steps ≤ (inputs.map budget).sum ∧
      footprint ⊆ seed ∪ (Ram.addressInterval w 0 H ∪
        Ram.addressInterval w heapLimit
          ((depth + 1) * ABI.frameSize (programControl session.program))) := by
  induction inputs generalizing state current seed with
  | nil =>
      exact ⟨[], state, current, 0, seed, .nil _ _ _, .nil, initial, arena,
        Nat.le_refl _, Finset.subset_union_left⟩
  | cons input inputs ih =>
      obtain ⟨reply, next, outcome, returned, observed, preserved, regions, cost⟩ :=
        step state current input initial arena (legal input (by simp))
      obtain ⟨replies, finish, finalMemory, steps, footprint, rest, repliesOk, final, small,
          time, space⟩ :=
        ih preserved regions.arena (fun x hx => legal x (by simp [hx])) (seed ∪ outcome.heapAccesses)
      refine ⟨(reply, outcome.heap) :: replies, finish, finalMemory,
        outcome.result.steps + steps, footprint, .cons outcome returned rest,
        .cons observed repliesOk, final, small, ?_, space.trans ?_⟩
      · simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add cost time
      · exact Finset.union_subset
          (Finset.union_subset Finset.subset_union_left
            (regions.accesses.trans Finset.subset_union_right)) Finset.subset_union_right

/-- Initialize once, even for an empty history. The actual initial cursor
determines the resident seed. The two stack intervals share a base, so the
larger interval covers all invocations regardless of the number of requests. -/
theorem SpaceRuns.exists_le_of_step
    {args : Env configuration} {current : State w heapLimit}
    {initDepth : Nat} {state : Value session.stateTy}
    (outcome : FunctionArenaExecution session.program session.init initDepth heapLimit
      current.placement (session.initArgs args) current.heap current.entry)
    (returned : outcome.value = session.initValue state)
    (initial : invariant state (State.ofExecution outcome))
    (regions : outcome.InRegions H) (reserved : current.cursor ≤ H)
    (inputs : List ι) (legal : ∀ input ∈ inputs, admissible input) :
    ∃ replies finish finalMemory steps footprint,
      SpaceRuns session args current (inputs.map encode) replies finish finalMemory
        steps (Ram.initialSegment w current.cursor) footprint ∧
      List.Forall₂ observes inputs replies ∧
      invariant finish finalMemory ∧
      ArenaRep finalMemory.placement finalMemory.cursor H finalMemory.heap finalMemory.entry ∧
      steps ≤ outcome.result.steps + (inputs.map budget).sum ∧
      footprint.card ≤ H + max ((initDepth + 1) * ABI.frameSize (programControl session.program))
        ((depth + 1) * ABI.frameSize (programControl session.program)) := by
  obtain ⟨replies, finish, finalMemory, steps, footprint, rest, repliesOk, final, small,
      time, space⟩ :=
    SpaceRun.exists_le_of_step encode invariant admissible budget observes step initial regions.arena
      inputs legal (Ram.initialSegment w current.cursor ∪ outcome.heapAccesses)
  refine ⟨replies, finish, finalMemory, outcome.result.steps + steps, footprint,
    ⟨initDepth, state, outcome, returned, steps, rest, rfl⟩, repliesOk, final, small,
    Nat.add_le_add_left time _,
    regions_card_le (heapLimit := heapLimit) reserved (space.trans ?_)⟩
  exact Finset.union_subset_union
    (Finset.union_subset_union (Finset.Subset.refl _) regions.accesses) (Finset.Subset.refl _)

end Ram.LanguageCompiler.Session
