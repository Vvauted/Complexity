/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.TraversalDepth
import Complexity.Language.Verification.Path

/-!
# A conditional store between two traversals

The first call increments and caps every entry on the left. When the
selected index lies before the cutoff, clear that cell and process the
right view. Both views may borrow disjoint regions of one object.
The second call needs its input on the heap returned by the clear.
-/

namespace Complexity.Language.Examples.TraversalSteps

open Complexity.Language.Examples.Traversal Ram.LanguageCompiler

source_program Batch importing Implementation where
  def process (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (stop : Nat) (limit : Nat) : Bool := do
    Implementation.boundedMap xs limit
    if i < stop then
      xs.set i 0
      Implementation.boundedMap ys limit
      return true
    else
      return false

variable (a b : Array Nat)

/-- The selected branch needs only facts about the initial inputs. -/
def ready (xs ys : Buffer .nat) (i stop _ : Nat) (h : Heap) : Prop :=
  xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys ∧ i < stop ∧ stop ≤ xs.length

/-- The clear survives the right traversal, which sees its original contents. -/
theorem process_total : Batch.process_contract (ready a b)
    (fun xs ys i _ limit _ result finish =>
      result = true ∧
      xs.Contents finish ((a.map fun x => min (x + 1) limit).setIfInBounds i 0) ∧
      ys.Contents finish (b.map fun x => min (x + 1) limit)) := by
  apply FunctionTotal.of_wp
  intro args initial
  rintro ⟨left, right, sep, active, fits⟩
  fail_if_success
    clear sep
    source_path +access calls [boundedMap_total_frame a, boundedMap_total_frame b]
      via Batch.imports.Implementation.embedding
    guard_goal_nums 1
  fail_if_success
    clear active
    source_path +access calls [boundedMap_total_frame a, boundedMap_total_frame b]
      via Batch.imports.Implementation.embedding
    apply And.intro
  source_path +access calls [boundedMap_total_frame a, boundedMap_total_frame b]
    via Batch.imports.Implementation.embedding
  have hi := active.trans_le fits
  refine ⟨rfl, ?_, by assumption⟩
  unfold Array.setIfInBounds
  split
  · heap_frame
  · rename_i outside
    rw [Array.size_map] at outside
    exact False.elim (outside (hi.trans_eq left.size_eq.symm))

/-- Include both calls, the intervening store and the actual branch. -/
def processBudget :=
  function_budget% Batch.program Batch.processId on (Batch.process_onArgs (ready a b))
    using [(boundedMap_workDepth a, boundedMap_total_frame a),
      (boundedMap_workDepth b, boundedMap_total_frame b)] via Batch.imports.Implementation.embedding

private def visit (size : Nat) := callCost Batch.program
  (Batch.imports.Implementation.map.toFun Implementation.boundedMapId) (boundedMapBodyBound size)

-- Each discarded call and the store have a sequencing jump. The comparison
-- costs four, the true branch adds three and initialization adds two.
example :
    let afterClear := visit b.size + 2 + (2 * fieldCount .bool + 2)
    ((processBudget a b).work, (processBudget a b).depth) =
      (visit a.size + 2 + (4 + ((writeCodeSize + 2 + afterClear) + 3)) + 2, 2) := rfl

-- The first traversal's result alone gives no frame for the second input.
#guard_msgs (drop info) in
#check_failure function_budget% Batch.program Batch.processId on (Batch.process_onArgs (ready a b))
  using [(boundedMap_workDepth a, boundedMap_total a),
    (boundedMap_workDepth b, boundedMap_total_frame b)] via Batch.imports.Implementation.embedding

end Complexity.Language.Examples.TraversalSteps
