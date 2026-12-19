/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic

/-!
# Word ranges inside optional arguments

[Argument ranges](ComplexityDocs/Verification/Arguments.html)

When a match selects `some`, reuse the argument's word bounds for the tag
and the selected fields. For a visible constructor no equation is needed.
The tag itself must fit even if both fields are zero.
-/

namespace ComplexityDocs.Verification.ArgumentPayload

open Complexity.Language Ram.LanguageCompiler

variable {w x y : Nat}

example (h : EnvFits w
    (Env.cons (τ := .option (.prod .nat .nat)) (some (x, y)) Env.empty)) :
    y < 2 ^ w ∧ 1 < 2 ^ w ∧ x < 2 ^ w := by
  ram_arguments using h

example (positive : 0 < w) :
    EnvFits w (Env.cons (τ := .option (.prod .nat .nat)) (some (0, 0)) Env.empty) := by
  fail_if_success solve | clear positive; ram_arguments
  ram_arguments

/-!
Keep the original argument and supply the branch equation in either direction.
An equation for a different argument gives no information about this one.
-/

example (arg other : Option (Nat × Nat)) (_unrelated : other = some (x, y))
    (tag : arg = some (x, y))
    (h : EnvFits w (Env.cons (τ := .option (.prod .nat .nat)) arg Env.empty)) :
    y < 2 ^ w ∧ x < 2 ^ w := by
  fail_if_success solve | clear tag; ram_arguments using h
  ram_arguments using h

/-!
For an abstract environment the equation can identify the head projection.
The buffer contributes its length. A word-sized index may still be outside
the view, so a read requires a separate index bound and heap evidence.
-/

example (args : Env [.option (.prod .nat (.buffer .nat))]) (xs : Buffer .nat)
    (tag : some (x, xs) = args.head) (h : EnvFits w args) (inside : x < xs.length) :
    x < xs.length ∧ xs.length < 2 ^ w ∧ x < 2 ^ w ∧ 1 < 2 ^ w := by
  fail_if_success solve | clear inside; ram_arguments using h
  exact ⟨inside, by clear inside; ram_arguments using h⟩

end ComplexityDocs.Verification.ArgumentPayload
