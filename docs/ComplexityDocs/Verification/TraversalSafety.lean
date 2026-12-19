/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.TraversalCompositionCompiled
import Complexity.Language.Heap.Frame

/-!
# Which traversal premises can be removed?

[Mapped prefixes](ComplexityDocs/Verification/MapPrefix.html) ·
[Reusing a read](ComplexityDocs/Verification/BufferAccess.html) ·
[Argument ranges](ComplexityDocs/Verification/Arguments.html)

In `boundedMap`, the source invariant identifies the next cell. The
successful read and the helper's heap equation suffice for the write.
The helper must still return the full increment, even on the branch
that immediately replaces its result by a smaller limit.

At any width, take the largest representable input. Clipping the result
to zero would fit. The helper already returned a number outside the
word range before the comparison can take place.
-/

namespace ComplexityDocs.Verification.TraversalSafety

open Complexity.Language Complexity.Language.Examples.Traversal Ram.LanguageCompiler

example (w : Nat) :
    ¬ FunctionRealizable Implementation.program w 0 Implementation.incrementId
      (fun args _ => args.head < 2 ^ w) := by
  intro allowed
  let x := 2 ^ w - 1
  have positive := Nat.two_pow_pos w
  have input : x < 2 ^ w := by omega
  have result : Implementation.program.eval Implementation.incrementId
      (Implementation.increment_args x) ⟨#[]⟩ = Part.some (.ok (x + 1), ⟨#[]⟩) :=
    congrFun (increment_eval x) ⟨#[]⟩
  have fits := allowed.fits_of_eval (program := Implementation.program)
    (fn := Implementation.incrementId) (args := Implementation.increment_args x) input result
  change x + 1 < 2 ^ w at fits
  omega

/-!
The two-call contract in `boundedMapPair` needs evidence that the
second view sees its original array. Equal nonempty views cannot use
the disjointness argument. A caller that intentionally aliases views
needs a contract for the contents left by the first call.
-/

example (xs : Buffer .nat) (nonempty : 0 < xs.length) : ¬ xs.Disjoint xs := by
  intro sep
  exact sep.location_ne nonempty nonempty rfl

end ComplexityDocs.Verification.TraversalSafety
