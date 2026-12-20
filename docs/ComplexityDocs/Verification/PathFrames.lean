/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Traversal
import Complexity.Language.Verification.Path
import Complexity.Language.Heap.Automation

/-!
# Two calls on disjoint views

[Source paths](ComplexityDocs/Verification/SourcePath.html) ·
[Heap frames](ComplexityDocs/Verification/FrameAutomation.html)

`boundedMapPair` updates two buffers in sequence. Both calls discard
their unit result. The first call can change the heap, so the second
needs an observation of the right buffer on the heap it receives.
Disjoint views may share a backing object.

Give `source_path calls` one total contract per call in execution order.
Both calls target the same function. The first contract preserves the
second input, and the second preserves the first output. With either
the separation proof or the first frame missing, the second input
remains a goal alongside the final postcondition.
-/

namespace ComplexityDocs.Verification.PathFrames

open Complexity.Language Complexity.Language.Examples.Traversal

/-- Both mapped arrays and every observation outside both views survive
in the heap returned by the second call. -/
theorem pair (leftContents rightContents : Array Nat) :
    Implementation.boundedMapPair_contract
      (fun xs ys _ heap => xs.Contents heap leftContents ∧
        ys.Contents heap rightContents ∧ xs.Disjoint ys)
      (fun xs ys limit initial _ finish =>
        xs.Contents finish (leftContents.map fun x => min (x + 1) limit) ∧
        ys.Contents finish (rightContents.map fun x => min (x + 1) limit) ∧
        ∀ {kind : CellTy} (other : Buffer kind) (contents : Array (CellValue kind)),
          xs.Disjoint other → ys.Disjoint other →
            other.Contents initial contents → other.Contents finish contents) := by
  apply FunctionTotal.of_wp
  intro args h ready
  have first := boundedMap_total_frame leftContents
  have second := boundedMap_total_frame rightContents
  fail_if_success
    rcases ready with ⟨left, right, sep⟩
    clear sep
    source_path calls [first, second]
    guard_goal_nums 1
  fail_if_success
    source_path calls [boundedMap_total leftContents, second]
    guard_goal_nums 1
  fail_if_success
    source_path calls [second, first]
    guard_goal_nums 1
  source_path calls [first, second]
  refine ⟨?_, by assumption, ?_⟩
  · buffer_frame
  · intro kind other a l r old
    buffer_frame

end ComplexityDocs.Verification.PathFrames
