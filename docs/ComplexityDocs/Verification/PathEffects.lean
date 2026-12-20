/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.TraversalComposition
import Complexity.Language.Verification.Path

/-!
# Move a sample after mapping two buffers

[Call frames](ComplexityDocs/Verification/PathFrames.html) ·
[Source paths](ComplexityDocs/Verification/SourcePath.html)

The imported traversal increments and caps every entry in two disjoint
views. Move one transformed entry to the second view, clear its source
and read the destination again. The two views can share an object.

Use `+access` to construct the stores from the current contents and
index bounds. The first read uses the traversal's returned heap.
The last read must survive the intervening clear. The contract and
the two writes each supply evidence at a different heap.
-/

namespace ComplexityDocs.Verification.PathEffects

open Complexity.Language Complexity.Language.Examples.Traversal

source_program Samples importing Implementation where
  def move (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (j : Nat) (limit : Nat) : Nat := do
    Implementation.boundedMapPair xs ys limit
    let sample ← xs.get i
    ys.set j sample
    xs.set i 0
    let moved ← ys.get j
    return moved

/-- Both final cells and the value returned by the last read are checked. -/
theorem move_total (a b : Array Nat) :
    Samples.move_contract
      (fun xs ys i j _ h => xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys ∧
        i < xs.length ∧ j < ys.length)
      (fun xs ys i j limit _ result finish =>
        ∃ hi : i < a.size, result = min (a[i] + 1) limit ∧
          finish.read xs i = .ok 0 ∧ finish.read ys j = .ok result) := by
  apply FunctionTotal.of_wp
  intro args h
  rintro ⟨left, right, sep, hi, hj⟩
  have mapBoth := boundedMapPair_total a b
  -- Without separation the traversal still needs its input proved.
  fail_if_success
    clear sep
    source_path +access calls [mapBoth] via Samples.imports.Implementation.embedding
    guard_goal_nums 1
  -- Without the destination bound the path cannot reach the postcondition.
  fail_if_success
    clear hj
    source_path +access calls [mapBoth] via Samples.imports.Implementation.embedding
    refine ⟨hi.trans_eq left.size_eq.symm, ?_⟩
  -- Leave the original read in scope to check that it cannot replace the final one.
  have old := right.read (hj.trans_eq right.size_eq.symm)
  source_path +access calls [mapBoth] via Samples.imports.Implementation.embedding
  refine ⟨hi.trans_eq left.size_eq.symm, ?_, ?_, ?_⟩
  · simp only [Array.getElem_map]
  · heap_frame
  · fail_if_success exact old
    assumption

end ComplexityDocs.Verification.PathEffects
