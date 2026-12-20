/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Complete.Space
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Space

/-!
# Consecutive compiled splay calls from paired work and depth

This projection of `run_with_space` keeps both instruction estimates for
the same history. Each preloaded invocation includes return and halt.
Initial loading and host query supply are outside the instruction count.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

/-- Run the requests in order, carrying the actual halted state into each
next launch. The uniform estimate charges the worst initial shape. The
second estimate keeps the exact initial and final potentials. -/
theorem run {w heapLimit : Nat} {placement : Nat → Ram.Word w}
    (key : Nat → Nat) (keys left right : Buffer .nat)
    (queries : Nat → Nat) (count : Nat) (initialTree : Tree Nat) {initialHeap : Heap}
    (input : Input key keys left right initialTree initialHeap)
    (capacity : FunctionCapacity Implementation.program Implementation.splayId w
      (initialTree.numNodes / 2) heapLimit)
    (keysFit : keys.length < 2 ^ w) (leftFit : left.length < 2 ^ w)
    (rightFit : right.length < 2 ^ w) (queriesFit : ∀ i, i < count → queries i < 2 ^ w)
    (initialEntry : Ram.Source.State w)
    (memory : HeapRep placement heapLimit initialHeap initialEntry) :
    ∃ history : SplayRunHistory heapLimit placement key keys left right queries count
        initialTree initialHeap initialEntry,
      ((∑ i ∈ Finset.range count, history.steps i : Nat) : ℝ) ≤
        (splayInstructionFactor : ℝ) * ((count : ℝ) *
          (3 * Real.logb 2 ((initialTree.numNodes + 1 : Nat) : ℝ) + 2) +
          (initialTree.numNodes : ℝ) *
            Real.logb 2 ((initialTree.numNodes + 1 : Nat) : ℝ)) ∧
      ((∑ i ∈ Finset.range count, history.steps i : Nat) : ℝ) +
          (splayInstructionFactor : ℝ) * potential (history.trees count) ≤
        (splayInstructionFactor : ℝ) * ((count : ℝ) *
          (3 * Real.logb 2 ((initialTree.numNodes + 1 : Nat) : ℝ) + 2) +
          potential initialTree) := by
  obtain ⟨history, uniform, telescoping, _⟩ :=
    run_with_space key keys left right queries count initialTree input capacity
      keysFit leftFit rightFit queriesFit initialEntry memory
  exact ⟨history, uniform, telescoping⟩

end Complexity.Language.Examples.Splay.Complete
