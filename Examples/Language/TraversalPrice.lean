import Examples.Language.TraversalCompositionCompiled

/-!
# Affine prices for in-place traversals

These identities normalize the upper bounds in `boundedMap_costBound` and
`boundedMapPair_costBound`. Actual branch costs may vary by element.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler

/-- One additional round, excluding the final guard shared by all lengths. -/
def mapSlope : Nat := loopBound 1 - loopBound 0

/-- The empty traversal retains initialization, the exit check and return. -/
theorem boundedMapBodyBound_affine (n : Nat) :
    boundedMapBodyBound n = mapSlope * n + boundedMapBodyBound 0 := by
  simp only [boundedMapBodyBound, mapSlope, loopBound, StmtCostBound.whileLinearBound,
    Nat.mul_one, Nat.mul_zero, Nat.add_sub_add_right, Nat.sub_zero]
  ac_rfl

/-- Both calls pay the same per-element price, with both fixed charges retained. -/
theorem boundedMapPairBodyBound_affine (m n : Nat) :
    boundedMapPairBodyBound m n = mapSlope * (m + n) + boundedMapPairBodyBound 0 0 := by
  simp only [boundedMapPairBodyBound, callCost, Ram.LocalCompiler.Function.callSteps, Nat.mul_add]
  rw [boundedMapBodyBound_affine m, boundedMapBodyBound_affine n]
  ac_rfl

example : 0 < boundedMapBodyBound 0 := by
  simp only [boundedMapBodyBound]
  omega

example : 0 < boundedMapPairBodyBound 0 0 := by
  simp only [boundedMapPairBodyBound]
  omega

end Complexity.Language.Examples.Traversal
