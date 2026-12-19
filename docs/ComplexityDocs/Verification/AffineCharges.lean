/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.AffineEnvelope

/-!
# Fixed charges in affine bounds

[Affine envelopes](ComplexityDocs/Verification/AffineEnvelope.html) · [Manual](ComplexityDocs.html)

A fixed charge can be expensive to evaluate. For example, a table builder
can accumulate the cost of a fixed number of stages. To bound repeated
uses of the table, keep the charge symbolic. Its parameters must be in
scope before choosing the two coefficients.
-/

namespace ComplexityDocs.Verification.AffineCharges

private def stages (fee : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => stages fee n + fee

private def charge (fee : Nat) := stages fee 4096

/-!
Specialize the work estimate once. The extra charge covers a final
operation even on an empty input.
-/

example (work : Nat → Nat) (estimate : ∀ n, work n ≤ (2 * n + 1) * charge 3) :
    ∃ a b : Nat, ∀ n : Nat, work n ≤ a * n + b := by
  program_envelope =>
    intro n
    have bound := estimate n

/-!
Two branches may use different charges. Here the scale is a square
and the second branch pays only a setup fee.
-/

example (fee : Nat) : ∃ a b : Nat, ∀ n : Nat,
    max (charge fee * (n ^ 2 + 1)) (charge 2) ≤ a * n ^ 2 + b := by
  program_envelope

/-!
If a match needs an ordinary definition, the tactic retries with the
usual transparency. Here the size is another name for the input.
-/

private def lengthOf (n : Nat) := n

example : ∃ a b : Nat, ∀ n : Nat, n ≤ a * lengthOf n + b := by
  program_envelope

/-!
An estimate alone does not make a varying multiplier uniform. Supply
a separate bound independent of the input before fitting the envelope.
-/

example : True := by
  fail_if_success
    have : ∃ a b : Nat, ∀ n fee : Nat, charge fee * n ≤ a * n + b := by
      program_envelope
  fail_if_success
    have : ∃ a b : Nat, ∀ n fee x : Nat, x ≤ n * fee → x ≤ a * n + b := by
      program_envelope
  trivial

end ComplexityDocs.Verification.AffineCharges
