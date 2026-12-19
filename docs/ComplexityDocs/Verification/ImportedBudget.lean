/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ImportsCompiled
import Examples.Language.TraversalCompiled
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-!
# Call a library function with an input-dependent price

[Underlying call rules](ComplexityDocs/Verification/FixedCall.html) ·
[Word headroom](ComplexityDocs/Verification/Headroom.html)

Use `arena_invoke_fixed using feasibility, totality, price via embedding`
inside a returning body. All three contracts must refer to the actual
called function. An imported function can write through its arguments.
It must keep its allocation cursor. The continuation receives the
return value, actual heap, source postcondition and result range.

The recursive factorial caller needs one live frame above the callee
and a word large enough for the result. The generated code binds the
result and returns it. The in-place example in
`Examples.Language.MapResources` instead uses a standalone call and
returns the original view at the resulting heap.
-/

namespace Complexity.Language.Examples.Imports

open Ram.LanguageCompiler

private abbrev inferred (n : Nat) : {bound : Nat // ∀ w limit cursor h, n.factorial < 2 ^ w →
    ArenaReturns Implementation.program w limit (n + 1) Implementation.factorialBody
      ⟨Implementation.factorial_args n, h⟩ cursor cursor bound} := ⟨_, by
  intro w limit cursor h fits
  have small := Nat.lt_of_le_of_lt (Nat.self_le_factorial n) fits
  arena_invoke_fixed using (Factorial.factorial_realizable n), Factorial.factorial_total,
    (Factorial.factorial_costBound_at n) via Implementation.imports.Factorial.Implementation.embedding
  intro value heap post valid
  arena_return_step⟩

-- The old function-level certificate counts initialization too.
example (n : Nat) : (inferred n).val + 2 = factorialBodyBound n := by rfl

/-!
Both imported functions have a natural argument and a natural return.
Even when their depths agree at zero, a certificate for increment
cannot be used for the factorial call. Keep the price open in this
check so it cannot reject the other function just by its cost.
-/

example (w limit cursor : Nat) (h : Heap) (fits : Nat.factorial 0 < 2 ^ w) :
    {bound : Nat // ArenaReturns Implementation.program w limit 1 Implementation.factorialBody
      ⟨Implementation.factorial_args 0, h⟩ cursor cursor bound} := ⟨_, by
  fail_if_success
    arena_invoke_fixed using (Traversal.increment_realizable (w := w)),
      Traversal.increment_total, Traversal.increment_costBound
      via Implementation.imports.Traversal.Implementation.embedding
  exact (inferred 0).property w limit cursor h fits⟩

end Complexity.Language.Examples.Imports
