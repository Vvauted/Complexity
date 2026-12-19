/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RepresentedExecution
import Complexity.Language.Heap.CellUpdate
import Complexity.Computability.Ram.Compiler.Language.Arena.CostTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Std.Tactic.Do

/-!
# Observing a borrowed argument after a write

The function returns unit. Its mathematical result is the array seen through
the original argument at the reached heap. The single-cell frame also covers
readers that overlap the writer but miss its destination.
-/

namespace Complexity.Language.Examples.BorrowedWrite

open scoped Part.TotalCorrectness
open Ram.LanguageCompiler

source_program Implementation where
  def put (xs : Buffer Nat) (i : Nat) (v : Nat) : Unit := do
    xs.set i v
    return

/-- A legal index suffices for both termination and the precise write footprint. -/
theorem put_total (a : Array Nat) :
    Implementation.put_contract (fun xs i _ h => xs.Contents h a ∧ i < a.size)
      (fun xs i v h _ finish => ∃ hi : i < a.size, xs.CellUpdate h finish a i hi v) := by
  apply (Implementation.put_contract_iff_triple _ _).mpr
  intro xs i v h
  rw [Implementation.put_eq]
  mvcgen
  rename_i entry pre
  obtain ⟨rfl, seen, hi⟩ := pre
  refine ⟨a, hi, seen, ?_⟩
  intro finish written _
  mvcgen
  exact ⟨hi, Buffer.CellUpdate.of_write seen written⟩

/-- Observe the first argument before and after the call. -/
def putRepresentation :
    FunctionRepresentation (Array Nat × Nat × Nat) (fun _ => Array Nat)
      Implementation.signatures[Implementation.putId] :=
  FunctionRepresentation.ofArgument
    (ArgumentRepresentation.cons (Representation.array .nat)
      (ArgumentRepresentation.cons Representation.nat
        (ArgumentRepresentation.single Representation.nat))) .here
    (fun _ => Representation.array .nat)

/-- The source write requires the index to be valid even though the mathematical
operation is defined on every input. -/
theorem put_refines :
    RepresentedFunction.Refines Implementation.program Implementation.putId
      putRepresentation (fun x => x.2.1 < x.1.size)
      (fun x => x.1.setIfInBounds x.2.1 x.2.2) := by
  rintro ⟨a, i, v⟩ hi
  apply (put_total a).consequence
  · intro args heap represented
    have index : i = args.tail.head := represented.2.1
    exact ⟨represented.1, index ▸ hi⟩
  · intro args heap value finish represented result
    have index : i = args.tail.head := represented.2.1
    have replacement : v = args.tail.tail.head := represented.2.2
    obtain ⟨bound, update⟩ := result
    simpa only [putRepresentation, FunctionRepresentation.ofArgument, Representation.array,
      Array.setIfInBounds_def, index, replacement, dif_pos bound] using update.contents

/-- Uniform compiler-derived charge for the body alone. -/
def putCost : ArenaPrice Implementation.program Implementation.putId 0 := by
  ram_source_fragment_cost

/-- The measured return retains the source frame and consumes no arena space. -/
theorem put_measured {w limit cursor : Nat} {xs : Buffer .nat} {i v : Nat}
    {heap : Heap} {a : Array Nat} (seen : xs.Contents heap a) (hi : i < a.size)
    (lengthFits : xs.length < 2 ^ w) (valueFits : v < 2 ^ w) :
    ArenaObservation Implementation.program Implementation.putId w limit 0
      (Implementation.put_args xs i v) heap cursor
      (fun finish _ last => last = cursor ∧ ∃ bound : i < a.size,
        xs.CellUpdate heap finish a i bound v) := by
  have total := FunctionTotal.wp (put_total a) (Implementation.put_args xs i v) heap ⟨seen, hi⟩
  apply ArenaMeasured.of_totalWP_post total
  ram_source_arena_walk using total as tailTotal

/-- The halt, changed contents, frame and time bound describe one invocation. -/
theorem put_execute_le {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs : Buffer .nat) (i v : Nat) (a : Array Nat) {heap : Heap}
    (seen : xs.Contents heap a) (hi : i < a.size) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Implementation.program Implementation.putId 0 limit placement
      (Implementation.put_args xs i v) heap cursor entry) :
    ∃ outcome : FunctionArenaExecution Implementation.program Implementation.putId 0 limit placement
        (Implementation.put_args xs i v) heap entry,
      xs.Contents outcome.heap (a.setIfInBounds i v) ∧
      xs.CellUpdate heap outcome.heap a i hi v ∧ outcome.cursor = cursor ∧
      outcome.result.steps ≤ putCost.invocation := by
  obtain ⟨lengthFits, valueFits⟩ : xs.length < 2 ^ w ∧ v < 2 ^ w := by
    ram_arguments using launch.arguments
  obtain ⟨outcome, contents, ⟨restored, _, frame⟩, _, _, bound⟩ :=
    (put_measured seen hi lengthFits valueFits).publish putCost put_refines launch
      (a, i, v) hi ⟨seen, rfl, rfl⟩
  exact ⟨outcome, contents, frame, restored, bound⟩

/-- Shape extension alone cannot transport the old array observation. -/
theorem shapeExtends_changes_contents (h : Heap) :
    let (xs, start) := h.alloc (τ := .nat) 1 7
    ∃ finish, Implementation.put xs 0 3 start = Part.some (.ok (), finish) ∧
      start.ShapeExtends finish ∧ xs.Contents start #[7] ∧
      xs.Contents finish #[3] ∧ ¬xs.Contents finish #[7] := by
  have seen := h.alloc_contents (τ := .nat) 1 7
  obtain ⟨out, finish, run, _, update⟩ :=
    (Implementation.put_total_iff _ _).mp (put_total #[7]) _ 0 3 _ ⟨seen, by decide⟩
  refine ⟨finish, run, update.frame.shape, seen, update.contents, fun stale => ?_⟩
  exact (by decide : (#[3] : Array Nat) ≠ #[7]) (update.contents.unique stale)

end Complexity.Language.Examples.BorrowedWrite
