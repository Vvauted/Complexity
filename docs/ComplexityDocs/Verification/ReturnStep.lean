/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Language.Syntax
import Complexity.Language.Eval.Simp

/-!
# Inferring the cost of a returning block

[Measured calls](ComplexityDocs/Verification/ReturnCall.html) ·
[Available stack](ComplexityDocs/Verification/ArenaDepth.html) ·
[Binary splits](ComplexityDocs/Verification/BinarySplit.html)

Give `ArenaReturns` an open body price by writing `⟨_, by …⟩`. Introduce
the input only inside the proof. This makes Lean reject a supposedly
uniform price that depends on a runtime value.

`arena_return_step` follows pure bindings, conditionals and returns. A
branch pays the larger of the two paths with their respective jumps.
A missing word bound remains a proof obligation.
-/

namespace ComplexityDocs.Verification.ReturnStep

open Complexity.Language Ram.LanguageCompiler

source_program Raise where
  def bump (x : Nat) : Nat := do
    return x + 1

  def capped (x : Nat) (limit : Nat) : Nat := do
    let next ← bump x
    if next < limit then
      return next
    else
      return limit

private theorem bump_total : FunctionTotal Raise.program Raise.bumpId
    (fun _ _ => True) (fun args h v finish => finish = h ∧ v = args.head + 1) := by
  apply (Raise.bump_total_iff (fun _ _ => True)
    (fun x h y finish => finish = h ∧ y = x + 1)).mpr
  intro x h _
  rw [Raise.bump_eq]
  exact ⟨x + 1, h, by simp [source_eval], rfl, rfl⟩

private def bumpPrice : { b : Nat // ∀ {w limit c x : Nat} {h : Heap},
    x + 1 < 2 ^ w →
    ArenaReturns Raise.program w limit 0 Raise.bumpBody ⟨Raise.bump_args x, h⟩ c c b } :=
  ⟨_, by
    intro w limit c x h fits
    fail_if_success solve | clear fits; arena_return_step
    arena_return_step⟩

/-!
`arena_invoke using measured, contract` binds the callee at the current
heap, arguments and cursor. It tries the precondition, argument ranges
and depth arithmetically. Introduce the actual return, final heap, source
postcondition and returned range in that order. The caller can have
spare stack capacity. No compiler frame arithmetic appears here.
-/

private def cappedPrice : { b : Nat // ∀ {w limit c x cap extra : Nat} {h : Heap},
    x + 1 < 2 ^ w → cap < 2 ^ w →
    ArenaReturns Raise.program w limit (extra + 1) Raise.cappedBody
      ⟨Raise.capped_args x cap, h⟩ c c b } :=
  ⟨_, by
    intro w limit c x cap extra h fits small
    arena_return_step
    arena_invoke using (bumpPrice.property fits), bump_total
    intro next finish post nextFits
    arena_return_step⟩

/-!
For a recursive example with two sibling calls, see
`Examples/Language/PeakCompiled.lean`. Its `layer` takes two symbolic
child prices and derives a local toll from the resulting expression.
The proof uses the first child's heap equation before the second call.
-/

end ComplexityDocs.Verification.ReturnStep
