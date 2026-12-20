/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.FramedCalls
import Examples.Language.TraversalDepth
import Examples.Language.CallObservations
import Complexity.Language.Verification.Path
import Complexity.Computability.Ram.Compiler.Language.LocalCalls

/-!
# Reusing traversal contracts across in-place updates

The imported traversal visits the left view, then the right, then the
left again. Each call needs contents on its own entry heap. The first
two frames transport those observations across the intervening writes.
-/

namespace Complexity.Language.Examples.Traversal.Alternating

open Ram.LanguageCompiler
variable (a b : Array Nat)

/-- Two disjoint views with arbitrary runtime caps. -/
def views (xs ys : Buffer .nat) (_ _ : Nat) (h : Heap) :=
  xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys

/-- The first update depends on the actual cap even though its size does not. -/
theorem adjustTotalForViews :
    adjust_contract (views a b)
      (fun xs ys cap q _ out finish =>
        out = ys ∧ xs.Contents finish (updated q (updated cap a)) ∧
          ys.Contents finish (updated q b)) := by
  apply FunctionTotal.of_wp
  intro args heap input
  -- The original left snapshot cannot justify the third visit.
  fail_if_success
    source_path +local calls [boundedMap_total_frame b, boundedMap_total_frame a]
      via imports.Implementation.embedding
  source_path +local calls [boundedMap_total_frame] via imports.Implementation.embedding
  exact ⟨rfl, by assumption, by buffer_frame⟩

/-- Normalize only the inferred prices, leaving the snapshots intact. -/
noncomputable def adjustBudgetForViews :
    FunctionBudgetOn program adjustId (adjust_onArgs (views a b)) :=
  function_budget% program adjustId on (adjust_onArgs (views a b)) +local using
    [boundedMap_total_frame, boundedMap_workDepth]
    via imports.Implementation.embedding simp [Array.size_map]

/-- Both caps share the same three-pass budget including initialization. -/
theorem adjustBoundsForViews :
    FunctionWorkDepth program adjustId (adjust_onArgs (views a b))
      (fun _ _ => price a.size b.size + 2) (fun _ _ => 2) :=
  (adjustBudgetForViews a b).property

variable (p : Nat)

/-- The two views may be disjoint slices of the same object. -/
def ready (xs ys : Buffer .nat) (cap _ : Nat) (h : Heap) :=
  cap = p ∧ xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys

/-- The return identifies the right view. Both observations hold on its final heap. -/
theorem adjustTotal :
    adjust_contract (ready a b p)
      (fun xs ys _ q _ out finish =>
        out = ys ∧ xs.Contents finish (updated q (updated p a)) ∧ ys.Contents finish (updated q b)) := by
  apply FunctionTotal.consequence (adjustTotalForViews a b)
  · exact fun _ _ input => input.2
  · rintro args heap value finish ⟨rfl, _⟩ output
    exact output

/-- The contract order is independent of the order of the three visits. -/
noncomputable def adjustBudget :
    FunctionBudgetOn program adjustId (adjust_onArgs (ready a b p)) :=
  function_budget% program adjustId on (adjust_onArgs (ready a b p)) +local using
    [boundedMap_total_frame, boundedMap_workDepth]
    via imports.Implementation.embedding

/-- All three passes share capacity. The function wrapper adds initialization. -/
theorem adjustBounds :
    FunctionWorkDepth program adjustId (adjust_onArgs (ready a b p))
      (fun _ _ => price a.size b.size + 2) (fun _ _ => 2) := by
  have paid : (adjustBudget a b p).work = price a.size b.size + 2 := by
    change passPrice a.size + (passPrice b.size +
      (passPrice (updated p a).size + (2 * fieldCount (.buffer .nat) + 2))) + 2 = _
    rw [show (updated p a).size = a.size from Array.size_map]
    rfl
  rw [← paid]
  exact (adjustBudget a b p).property

example : (imports.Implementation.map.toFun Implementation.boundedMapId).val =
    (Ramp.imports.Implementation.map.toFun Implementation.boundedMapId).val := rfl

/-- Equal initial contents let the first two calls reuse a single pair.
The third call still needs the updated contents on the left. -/
theorem repeated :
    FunctionWorkDepth program adjustId (adjust_onArgs (ready a a p))
      (fun _ _ => price a.size a.size + 2) (fun _ _ => 2) := by
  ram_source_bounds_intro (xs ys cap q)
  rintro heap ⟨rfl, l, r, sep⟩
  have before := boundedMap_total_frame a
  have after := boundedMap_total_frame (updated cap a)
  have initialCost := boundedMap_workDepth a
  have laterCost := boundedMap_workDepth (updated cap a)
  -- Both final specifications apply, even though only one includes a frame.
  fail_if_success
    ram_source_calls +local using
      [before, initialCost, after, laterCost, boundedMap_total (updated cap a)]
      via imports.Implementation.embedding
  -- The first resource domain cannot be reused after the left update.
  fail_if_success
    ram_source_calls +local using [before, initialCost, after]
      via imports.Implementation.embedding
  -- The other caller imports this same helper at the same numeric index.
  fail_if_success
    ram_source_calls +local using [before, initialCost, after, laterCost]
      via Ramp.imports.Implementation.embedding
  ram_source_calls +local using [after, initialCost, laterCost, before]
    via imports.Implementation.embedding
  all_goals simp only [price, passPrice, updated, Array.size_map, Nat.le_refl]

end Complexity.Language.Examples.Traversal.Alternating
