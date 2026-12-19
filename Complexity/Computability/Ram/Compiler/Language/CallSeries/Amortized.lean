/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.Amortized
import Complexity.Computability.Ram.Compiler.Language.CallSeries
import Mathlib.Data.Nat.Cast.Basic

/-!
# Amortized instruction bounds for consecutive calls

`History.run` identifies `steps i` with the complete preloaded invocation count.
Use `History.post` and the algorithm's potential argument to prove the local
inequality for each call. The charge may vary with the index and the history.
It bounds work plus the change in credit, so it adds no further instructions.
Both endpoint potentials survive the sum, even for an empty history.
-/

namespace Ram.LanguageCompiler.CallSeries.History

open Complexity.Language Finset

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {α : Type} {w limit : Nat} {placement : Nat → Word w}
    {count : Nat} {initial : α} {heap : Heap} {entry : Source.State w}
    {plan : CallSeries program fn α}
    (history : plan.History limit placement count initial heap entry)

/-- Express the sum of actual instruction counts in any additive units.
The conclusion bounds only the image under `units`. No order reflection or
nonnegativity of the potential is required. -/
theorem map_sum_steps_add_potential_le
    {β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β]
    (units : Nat →+ β) (potential : α → β) (charge : Nat → β)
    (step : ∀ i, i < count → units (history.steps i) + potential (history.models (i + 1)) ≤
      charge i + potential (history.models i)) :
    units (∑ i ∈ range count, history.steps i) + potential (history.models count) ≤
      (∑ i ∈ range count, charge i) + potential initial := by
  simpa only [map_sum, history.initial_model] using
    sum_range_add_potential_le (cost := fun i => units (history.steps i))
      (potential := fun i => potential (history.models i)) (charge := charge) step

/-- Sum actual steps with a model potential and a possibly varying charge.
The natural cast covers both natural credits and real-valued potentials. -/
theorem sum_steps_add_potential_le
    {β : Type*} [AddCommMonoidWithOne β] [PartialOrder β] [IsOrderedCancelAddMonoid β]
    (potential : α → β) (charge : Nat → β)
    (step : ∀ i, i < count → (history.steps i : β) + potential (history.models (i + 1)) ≤
      charge i + potential (history.models i)) :
    ((∑ i ∈ range count, history.steps i : Nat) : β) + potential (history.models count) ≤
      (∑ i ∈ range count, charge i) + potential initial :=
  history.map_sum_steps_add_potential_le (Nat.castAddMonoidHom β) potential charge step

/-- A constant natural charge pays for every call and retains the final credit. -/
theorem sum_steps_add_potential_le_mul (potential : α → Nat) (charge : Nat)
    (step : ∀ i, i < count → history.steps i + potential (history.models (i + 1)) ≤
      charge + potential (history.models i)) :
    (∑ i ∈ range count, history.steps i) + potential (history.models count) ≤
      count * charge + potential initial := by
  simpa only [Nat.cast_id, sum_const, card_range, Nat.nsmul_eq_mul] using
    history.sum_steps_add_potential_le potential (fun _ => charge) step

end Ram.LanguageCompiler.CallSeries.History
