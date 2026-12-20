/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.TraversalCompositionCompiled
import Complexity.Computability.Ram.Compiler.Language.CallBudget
import Complexity.Computability.Ram.Compiler.Language.FunctionDepth
import Complexity.Computability.Ram.Compiler.Language.UniformDepth

/-!
# Internal call depth of in-place traversals

Each iteration calls the increment helper. Two sequential traversals reuse
the same capacity. These bounds concern realized returns and exclude the
outer invocation. The work contract still requires the initial buffer contents.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler

/-- The increment helper makes no calls. -/
def incrementDepth : FunctionDepth Implementation.program Implementation.incrementId :=
  function_depth% Implementation.program Implementation.incrementId

/-- Every round can use the same helper frame. -/
def boundedMapDepth : FunctionDepth Implementation.program Implementation.boundedMapId :=
  function_depth% Implementation.program Implementation.boundedMapId using incrementDepth.property

/-- Both traversals fit the same stack above the caller. -/
def boundedMapPairDepth : FunctionDepth Implementation.program Implementation.boundedMapPairId :=
  function_depth% Implementation.program Implementation.boundedMapPairId using
    boundedMapDepth.property

example : incrementDepth.val = 0 := rfl
example : boundedMapDepth.val = 1 := rfl
example : boundedMapPairDepth.val = 2 := rfl

/-- Reuse the size-dependent body work and the uniform internal call depth
on precisely the buffer observation used by the work proof. -/
theorem boundedMap_workDepth (contents : Array Nat) :
    FunctionWorkDepth Implementation.program Implementation.boundedMapId
      (fun args heap => args.head.Contents heap contents)
      (fun _ _ => boundedMapBodyBound contents.size) (fun _ _ => 1) :=
  FunctionWorkDepth.of_uniform_depth (boundedMap_costBound contents) boundedMapDepth.property

-- Check both prices against the independently compiled pair and its uniform depth.
example (left right : Array Nat) :
    let budget := function_budget% Implementation.program Implementation.boundedMapPairId
      on (Implementation.boundedMapPair_onArgs fun xs ys _ heap =>
        xs.Contents heap left ∧ ys.Contents heap right ∧ xs.Disjoint ys)
      using [(boundedMap_workDepth left, boundedMap_total_frame left),
        (boundedMap_workDepth right, boundedMap_total right)]
    (budget.work, budget.depth) = (boundedMapPairBodyBound left.size right.size,
      boundedMapPairDepth.val) := rfl

end Complexity.Language.Examples.Traversal
