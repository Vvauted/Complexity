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
# Reusing individual calls across linked tables

`adjust` traverses the left view, the right view and then the left again.
Each successful equation fixes the arguments, starting heap and returned
heap of one call. List those proofs explicitly in any order with `+local`.
Use `via` to transport the selected proofs into the caller's table.
Each call checks its input on the heap returned by the preceding call.

The equations supply the unit returns and the reached heaps. For each
pass, `boundedMap_eval_frame` also supplies the updated contents and a
frame. Use the frame and separation to recover the other view. The
paired proof needs a work and depth certificate for each reached array,
including the already updated left view.
-/

namespace ComplexityDocs.Verification.PointwiseCalls

open Complexity.Language Ram.LanguageCompiler
open Complexity.Language.Examples.Traversal
open Complexity.Language.Examples.Traversal.Alternating

/-- The caller returns the right view on the third heap. Both left
passes contribute to the body price and all three calls share depth. -/
theorem linked {xs ys : Buffer .nat} {a b : Array Nat} {h : Heap}
    (p q : Nat) (left : xs.Contents h a) (right : ys.Contents h b)
    (sep : xs.Disjoint ys) :
    ∃ f, TotalWP program adjustBody (fun _ => False)
        (fun v s => v = ys ∧ s.heap = f ∧ xs.Contents f (updated q (updated p a)) ∧
          ys.Contents f (updated q b)) ⟨adjust_args xs ys p q, h⟩ ∧
      StmtWorkDepth program adjustBody ⟨adjust_args xs ys p q, h⟩ (price a.size b.size) 2 := by
  obtain ⟨h₁, first, x₁, f₁⟩ := boundedMap_eval_frame xs p left
  -- The first frame alone cannot preserve the other view.
  fail_if_success (clear sep; have : ys.Contents h₁ b := by heap_frame)
  have y₁ := f₁.contents sep right
  obtain ⟨h₂, second, y₂, f₂⟩ := boundedMap_eval_frame ys q y₁
  have x₂ := f₂.contents sep.symm x₁
  obtain ⟨h₃, third, x₃, f₃⟩ := boundedMap_eval_frame xs q x₂
  refine ⟨h₃, ?_, ?_⟩
  · -- This is a genuine run on the initial heap. The second call starts
    -- on h₁. The correct equation in the context must be selected explicitly.
    obtain ⟨_, stale, _, _⟩ := boundedMap_eval_frame ys q right
    fail_if_success
      source_path +local calls [third, first, stale] via imports.Implementation.embedding
    -- The general and exact contracts both apply to the first call.
    fail_if_success
      source_path +local calls [third, first, second, boundedMap_total_frame a]
        via imports.Implementation.embedding
    source_path +local calls [third, first, second] via imports.Implementation.embedding
    exact ⟨rfl, rfl, x₃, f₃.contents sep y₂⟩
  · -- Ramp imports the same helper into a different program.
    fail_if_success
      ram_source_calls +local using [third, boundedMap_workDepth b,
        boundedMap_workDepth (updated p a), boundedMap_workDepth a, second, first]
        via Ramp.imports.Implementation.embedding
    -- The second call uses q. A proof at p would need evidence that p = q.
    obtain ⟨_, wrong, _, _⟩ := boundedMap_eval_frame ys p y₁
    fail_if_success
      ram_source_calls +local using [third, boundedMap_workDepth b,
        boundedMap_workDepth (updated p a), boundedMap_workDepth a, wrong, first]
        via imports.Implementation.embedding
    ram_source_calls +local using [third, boundedMap_workDepth b,
      boundedMap_workDepth (updated p a), boundedMap_workDepth a, second, first]
      via imports.Implementation.embedding
    all_goals simp only [price, passPrice, updated, Array.size_map, Nat.le_refl]

end ComplexityDocs.Verification.PointwiseCalls
