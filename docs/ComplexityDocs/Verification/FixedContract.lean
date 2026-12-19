/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ImportsCompiled
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedContract

/-!
# Reuse contracts across call sites

`FixedContract.mk` collects three proofs about one function. Their
input predicates may differ. The contract can depend on the snapshot,
the call argument or the chosen word width. Each call still needs
all three predicates on its own input heap.

* For a local call write `arena_invoke_fixed contract evidence`.
  See `Examples.Language.DisjointSteps` for an example with two
  subviews of a shared object. The second observation follows from
  the first frame and an explicit disjointness proof.
* For an imported operation append `via embedding`. In
  `Examples.Language.StagedResources` both calls write to the same
  view. The second contract uses the first postcondition and the
  arithmetic bound on the new cells.
* For a one-off call the separate
  [three proofs](ComplexityDocs/Verification/ImportedBudget.html)
  work without packaging.

This caller reserves two spare levels. The callee's recursion bound
need not be padded manually. Increasing nesting capacity leaves the
instruction charge unchanged.
-/

namespace Complexity.Language.Examples.Imports

open Ram.LanguageCompiler

private abbrev recursiveCall (w n : Nat) :=
  FixedContract.mk (Factorial.factorial_realizable (w := w) n)
    Factorial.factorial_total (Factorial.factorial_costBound_at n)

private abbrev spare (n : Nat) : {bound : Nat // ∀ w limit cursor h, n.factorial < 2 ^ w →
    ArenaReturns Implementation.program w limit (n + 3) Implementation.factorialBody
      ⟨Implementation.factorial_args n, h⟩ cursor cursor bound} := ⟨_, by
  intro w limit cursor h fits
  have small := Nat.lt_of_le_of_lt (Nat.self_le_factorial n) fits
  arena_invoke_fixed contract (recursiveCall w n)
    via Implementation.imports.Factorial.Implementation.embedding
  intro value heap post valid
  arena_return_step⟩

example (n : Nat) : (spare n).val + 2 = factorialBodyBound n := rfl

-- Dropping the comparison must leave a nesting obligation.
example (n k w limit cursor : Nat) (h : Heap) (fits : n.factorial < 2 ^ w)
    (room : ∀ j, j ≤ n → j ≤ k) :
    {bound : Nat // ArenaReturns Implementation.program w limit (k + 1)
      Implementation.factorialBody ⟨Implementation.factorial_args n, h⟩
      cursor cursor bound} := ⟨_, by
  have small := Nat.lt_of_le_of_lt (Nat.self_le_factorial n) fits
  arena_invoke_fixed contract (recursiveCall w n)
    via Implementation.imports.Factorial.Implementation.embedding
  · intro _ _ _ _
    arena_return_step
  · guard_target = n ≤ k
    exact room n le_rfl⟩

end Complexity.Language.Examples.Imports
