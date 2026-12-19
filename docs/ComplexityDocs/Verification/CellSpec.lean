/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.CellSpec
import Std.Tactic.Do

/-!
# Verify a read and write from one observed cell

Import `Complexity.Language.Eval.CellSpec` and use `mvcgen_cells` to select
both cell rules. Each invocation excludes the registered array rules locally.
Ordinary `mvcgen` still uses whole-array observations.

Here the caller knows only the value at `i`.
Doubling it needs the same observation twice because the read keeps the heap.
The write produces a new heap, so use its equation to observe the new value.
-/

namespace ComplexityDocs.Verification.CellSpec

open Complexity.Language
open scoped Std.Do Part.TotalCorrectness

example (xs : Buffer .nat) (i n : Nat) :
    ⦃fun heap => ⌜Heap.read heap xs i = Except.ok n⌝⦄
    (do
      let x ← xs.readM i
      xs.writeM i (x + x))
    ⦃⇓ _ finish => ⌜finish.read xs i = .ok (n + n)⌝⦄ := by
  mvcgen_cells
  rename_i observed
  refine ⟨n, observed, ?_⟩
  mvcgen_cells
  refine ⟨n, observed, ?_⟩
  intro finish written
  exact Heap.read_write written

/-!
Both rules require a successful read even if the continuation ignores the
result. At the first index past the view, no witness exists, even when the
underlying object extends beyond the view.
-/

example {kind : CellTy} (xs : Buffer kind) (heap : Heap) :
    ¬ ∃ old, heap.read xs xs.length = .ok old := by
  rintro ⟨old, observed⟩
  obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp observed
  exact Nat.lt_irrefl _ bound

end ComplexityDocs.Verification.CellSpec
