/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferCompiled
import Complexity.Computability.Ram.Compiler.Language.CallSeries
import Complexity.Computability.Ram.Compiler.Language.Heap.ViewRange

/-!
# Repeated conditional updates of a single view

The host chooses an index and an offer for each invocation of `Ops.lower`.
Indices may repeat. Each call reads the current array and writes at most
the selected cell. A declined offer leaves the array unchanged.
-/

namespace Complexity.Language.Examples.Offer

open Ram.LanguageCompiler

/-- One invocation returns the previous element and keeps the smaller value.
The frame and instruction bound refer to the same invocation. -/
structure LowerPost (xs : Buffer .nat) (index offer : Nat) (model : Array Nat)
    (heap : Heap) (old : Nat) (next : Array Nat) (finish : Heap) (steps : Nat) : Prop where
  index_lt : index < model.size
  old_eq : old = model[index]'index_lt
  next_eq : next = model.set index (min old offer) index_lt
  update : xs.CellUpdate heap finish model index index_lt (min old offer)
  steps_le : steps ≤ lowerBudget.steps

/-- The model at each boundary is the actual contents of the borrowed view. -/
def lowerSeries (xs : Buffer .nat) (indices offers : Nat → Nat) :
    CallSeries Ops.program Ops.lowerId (Array Nat) where
  args i _ := Ops.lower_args xs (indices i) (offers i)
  valid model heap := xs.Contents heap model
  post i := LowerPost xs (indices i) (offers i)

variable {w limit count : Nat} {placement : Nat → Ram.Word w}
    {xs : Buffer .nat} {indices offers : Nat → Nat} {initial : Array Nat}
    {heap : Heap} {entry : Ram.Source.State w}

/-- Run the requested prefix from represented memory. The stored object and
stack capacity already bound the view length, hence every legal index fits.
Only incoming offers need a separate word-range proof. Each selected
invocation retains its depth evidence for subsequent address bounds. -/
theorem lower_history_within
    (contents : xs.Contents heap initial) (memory : HeapRep placement limit heap entry)
    (capacity : FunctionCapacity Ops.program Ops.lowerId w 0 limit)
    (legal : ∀ i, i < count → indices i < xs.length)
    (fits : ∀ i, i < count → offers i < 2 ^ w) :
    ∃ history : (lowerSeries xs indices offers).History limit placement count initial heap entry,
      ∀ i hi, (history.call i hi).Within 0 := by
  have lengthFits := memory.view_length_lt contents.valid capacity
  apply (lowerSeries xs indices offers).exists_history_with
    (keep := fun _ _ _ _ result => result.Within 0) contents memory
  intro i hi model h e observed represented
  change xs.Contents h model at observed
  have index : indices i < model.size := by
    rw [observed.size_eq]
    exact legal i hi
  have launch : FunctionLaunch Ops.program Ops.lowerId 0 limit placement
      (Ops.lower_args xs (indices i) (offers i)) h e := by
    refine ⟨capacity, ?_, represented⟩
    have indexFits := (legal i hi).trans lengthFits
    have offerFits := fits i hi
    ram_arguments
  obtain ⟨outcome, ⟨bound, old, update⟩, paid, kept⟩ :=
    lowerBudget.execute_within launch (lower_total model) ⟨observed, index⟩
  exact ⟨outcome, _, update.contents, ⟨bound, old, rfl, update, paid⟩, kept⟩

/-- A history alone suffices to observe return values, updates and step counts. -/
theorem lower_history
    (contents : xs.Contents heap initial) (memory : HeapRep placement limit heap entry)
    (capacity : FunctionCapacity Ops.program Ops.lowerId w 0 limit)
    (legal : ∀ i, i < count → indices i < xs.length)
    (fits : ∀ i, i < count → offers i < 2 ^ w) :
    Nonempty ((lowerSeries xs indices offers).History limit placement count
      initial heap entry) := by
  obtain ⟨history, _⟩ := lower_history_within contents memory capacity legal fits
  exact ⟨history⟩

/-- A second offer to the same cell reads the value left by the first call. -/
theorem lower_repeat
    (history : (lowerSeries xs indices offers).History limit placement count initial heap entry)
    (i : Nat) (hi : i + 1 < count) (same : indices (i + 1) = indices i) :
    (history.call (i + 1) hi).value =
      min (α := Nat) (history.call i (Nat.lt_of_succ_lt hi)).value (offers i) := by
  have first := history.post i (Nat.lt_of_succ_lt hi)
  have second := history.post (i + 1) hi
  simp only [second.old_eq, same, first.next_eq, Array.getElem_set_self]

/-- A single out-of-bounds request precludes a successful history of the prefix. -/
theorem no_lower_history_of_out_of_bounds
    (i : Nat) (hi : i < count) (bad : xs.length ≤ indices i) :
    ¬ Nonempty ((lowerSeries xs indices offers).History limit placement count
      initial heap entry) := by
  rintro ⟨history⟩
  have current : xs.Contents (history.heaps i) (history.models i) := history.valid i hi.le
  exact (Nat.not_lt_of_ge bad) ((history.post i hi).index_lt.trans_eq current.size_eq)

end Complexity.Language.Examples.Offer
