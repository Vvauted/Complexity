/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.TraversalCompiled
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedContract

/-!
# One reusable contract for the in-place traversal

Choose the array at the instant of the call. Neither its backing buffer
nor the current heap is fixed until the caller supplies the observation.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler

/-- Package the width evidence, frame theorem and size-dependent price. -/
abbrev mapContract {w : Nat} (positive : 0 < w) (a : Array Nat)
    (increments : ∀ i (h : i < a.size), a[i] + 1 < 2 ^ w) :=
  FixedContract.mk (boundedMap_realizable positive a increments)
    (boundedMap_total_frame a) (boundedMap_costBound a)

end Complexity.Language.Examples.Traversal
