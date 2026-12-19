/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.UpdatedView

/-!
# Passing an overlapping array to the next call

[Single-cell contracts](ComplexityDocs/Verification/CellUpdate.html) ·
[Reading one cell](ComplexityDocs/Verification/CellObservation.html)

Suppose a helper updates `xs[i]` and the next helper requires the entire
array behind `ys`. Keep the original observation `seen` of `ys` and the
first helper's `CellUpdate`. Then `update.contents_after seen` supplies the
second observation. The mathematical array `xs.afterStore i v ys b` uses
the original reader array `b`. Computing it adds no source instructions.
-/

namespace ComplexityDocs.Verification.UpdatedView

open Complexity.Language

/-- The next helper can reuse its index bound even if the value changed. -/
example {τ : CellTy} {xs ys : Buffer τ} {h middle : Heap}
    {a b : Array (CellValue τ)} {i j : Nat} {hi : i < a.size} {v : CellValue τ}
    (update : xs.CellUpdate h middle a i hi v) (seen : ys.Contents h b) (hj : j < b.size) :
    ∃ current, ys.Contents middle current ∧ j < current.size :=
  ⟨_, update.contents_after seen, by simpa using hj⟩

private def whole : Buffer .bool := ⟨0, 0, 4⟩
private def tail : Buffer .bool := ⟨0, 2, 2⟩
private def initial : Heap := ⟨#[.buffer .bool #[true, false, false, true]]⟩

private theorem before : whole.Contents initial #[true, false, false, true] :=
  ⟨#[true, false, false, true], rfl, by decide, rfl⟩

private theorem seen : tail.Contents initial #[false, true] :=
  ⟨#[true, false, false, true], rfl, by decide, rfl⟩

/-- The writer's index two is the reader's index zero. -/
example : tail.Contents ⟨#[.buffer .bool #[true, false, true, true]]⟩ #[true, true] := by
  apply (Buffer.CellUpdate.of_write (i := 2) (new := true) before rfl).contents_after seen

/-- A store immediately before the reader leaves its first cell false. -/
example : tail.Contents ⟨#[.buffer .bool #[true, true, false, true]]⟩ #[false, true] := by
  apply (Buffer.CellUpdate.of_write (i := 1) (new := true) before rfl).contents_after seen

/-- An empty view remains valid even at the destination itself. -/
example : (⟨0, 2, 0⟩ : Buffer .bool).Contents
    ⟨#[.buffer .bool #[true, false, true, true]]⟩ #[] := by
  have empty : (⟨0, 2, 0⟩ : Buffer .bool).Contents initial #[] :=
    ⟨#[true, false, false, true], rfl, by decide, rfl⟩
  apply (Buffer.CellUpdate.of_write (i := 2) (new := true) before rfl).contents_after empty

end ComplexityDocs.Verification.UpdatedView
