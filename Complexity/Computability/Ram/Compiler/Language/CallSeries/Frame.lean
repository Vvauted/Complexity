/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallSeries
import Complexity.Language.Heap.FrameSequence

/-!
# Observations across a series of compiled calls

Use the postcondition at each invocation to select its allowed writes.
A read-only view may share storage with changed cells if its own cells
are outside those regions.
-/

namespace Ram.LanguageCompiler.CallSeries.History

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {α : Type} {w limit count : Nat}
    {placement : Nat → Word w} {initial : α} {heap : Heap} {entry : Source.State w}
    {plan : CallSeries program fn α}
    (history : plan.History limit placement count initial heap entry)

/-- The complete frame relates the initial heap to the last real return. -/
theorem frame (allowed : Nat → Set (Nat × Nat))
    (each : ∀ i, i < count →
      Heap.PreservesOutside (allowed i) (history.heaps i) (history.heaps (i + 1))) :
    Heap.PreservesOutside (⋃ i < count, allowed i) heap (history.heaps count) := by
  have kept := Heap.PreservesOutside.prefix history.heaps allowed each
  rw [history.initial_heap] at kept
  exact kept

/-- Recover the initial contents at the final heap, allowing different
write sites at each step. -/
theorem contents (allowed : Nat → Set (Nat × Nat))
    (each : ∀ i, i < count →
      Heap.PreservesOutside (allowed i) (history.heaps i) (history.heaps (i + 1)))
    {kind : CellTy} {xs : Buffer kind} {a : Array (CellValue kind)}
    (seen : xs.Contents heap a)
    (miss : ∀ i, i < count → ∀ j, j < xs.length →
      (xs.object, xs.offset + j) ∉ allowed i) :
    xs.Contents (history.heaps count) a := by
  exact Heap.PreservesOutside.contents_prefix history.heaps allowed each
    (by rw [history.initial_heap]; exact seen) miss

end Ram.LanguageCompiler.CallSeries.History
