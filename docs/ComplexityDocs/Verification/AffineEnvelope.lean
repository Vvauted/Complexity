/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.AffineEnvelope

/-!
# Fitting a uniform affine envelope

[Choosing a tactic](ComplexityDocs/Verification/Automation.html) · [Manual](ComplexityDocs.html)

Use `program_envelope` to find two natural coefficients that work for every
input. The size expression can be nonlinear. The estimate is pointwise, so
the intercept must also cover the cost at size zero.

The `=>` block prepares one inequality. Specialize an estimate with `have`
to put it in the local context. Lean can attach source metadata to the
remaining goal after this step.
-/

namespace ComplexityDocs.Verification.AffineEnvelope

example (cost : Nat → Nat) (h : ∀ n, cost n ≤ 3 * n ^ 2 + 4) :
    ∃ a b : Nat, ∀ k : Nat, cost k ≤ a * k ^ 2 + b := by
  program_envelope =>
    intro k
    have major := h k

/-!
## A second comparison inside a sum

The first estimate leaves a linear term. The second comparison pays for
that term with the same square, even at `n = 0`. The setup parameter is
available before the coefficients are chosen.
-/

example (setup : Nat) (cost : Nat → Nat) (h : ∀ n, cost n ≤ 2 * n ^ 2 + n + 3) :
    ∃ a b : Nat, ∀ n : Nat, setup + cost n ≤ a * n ^ 2 + b := by
  program_envelope =>
    intro n
    have h₁ := h n
    have h₂ : n ≤ n ^ 2 := Nat.le_pow (by decide)

/-!
The default form introduces all inputs and hypotheses. A comparison can
fail to give a bound, as in the cycle through `y` below. The tactic can
still use the route through `z`.
-/

example : ∃ a b : Nat, ∀ n x y z : Nat,
    x ≤ y → y ≤ x → x ≤ z → n ≥ z → x ≤ a * n + b := by
  program_envelope

example (limit : Nat) : ∃ a b : Nat, ∀ n : Nat, n ≤ limit → n + 1 ≤ a * 0 + b := by
  program_envelope

/-!
The size may be written as `id n`. After rewriting the input, a local
`let` can share the argument of two branches. Taking their maximum
preserves the bound even if the divisor is zero.
-/

example (fee : Nat) : ∃ a b : Nat, ∀ raw n d : Nat, raw = n →
    (let m := raw - 1; max (fee * m) (m / d + 1)) ≤ a * id n + b := by
  program_envelope =>
    intro raw n d same
    rw [same]

/-!
## Limits of the search

A multiplier introduced after the coefficients cannot itself become a
coefficient, even through a local comparison. At size zero, two opposite
comparisons still leave the common value unbounded.
-/

example : True := by
  fail_if_success
    have : ∃ a b : Nat, ∀ n k : Nat, k * n ≤ a * n + b := by program_envelope
  fail_if_success
    have : ∃ a b : Nat, ∀ n k x : Nat, x ≤ k * n → x ≤ a * n + b := by program_envelope
  fail_if_success
    have : ∃ a b : Nat, ∀ x y : Nat, x ≤ y → y ≤ x → x ≤ a * 0 + b := by
      program_envelope
  trivial

/-!
Each branch can use at most two local comparisons. Combine longer chains
explicitly before fitting the envelope.
-/

example : ∃ a b : Nat, ∀ x y z n : Nat, x ≤ y → y ≤ z → z ≤ n → x ≤ a * n + b := by
  fail_if_success program_envelope
  program_envelope =>
    intro x y z n hxy hyz hzn
    have hxz := Nat.le_trans hxy hyz

/-!
Both coefficients must be inferred. If the statement fixes the intercept
to zero, give the witnesses directly.
-/

example : ∃ a _b : Nat, ∀ n : Nat, n ≤ a * n + 0 := by
  fail_if_success program_envelope
  exact ⟨1, 0, fun n => by simp⟩

end ComplexityDocs.Verification.AffineEnvelope
