/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Complete.Space
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Space

/-!
# Consecutive compiled splay calls from paired work and depth

Each launch uses source totality and both projections of one resource proof
at the current tree. The amortized estimates and the union of touched words
concern the same preloaded invocations, including return and halt. Initial loading and
host query supply are outside the instruction count.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

/-- Run the requests in order, carrying the actual halted state into each
next launch. The uniform estimate charges the worst initial shape. The
second estimate retains both potentials. The physical bound counts each
address once across all calls, including reused stack words. -/
theorem run_with_space {w heapLimit : Nat} {placement : Nat → Ram.Word w}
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
          potential initialTree) ∧
      (accesses history).card ≤ splaySequenceCapacity heapLimit initialTree.numNodes := by
  let plan : CallSeries Implementation.program Implementation.splayId (Tree Nat) := {
    args := fun i tree => Implementation.splay_args keys left right (root tree) (queries i)
    valid := fun tree h => Input key keys left right tree h ∧
      tree.inorder = initialTree.inorder ∧ tree.numNodes = initialTree.numNodes
    post := fun i tree h value next finish steps =>
      value = root next ∧
      SplayTrace (searchFocus key (queries i) tree) tree next (searchDepth key (queries i) tree) ∧
      Heap.PreservesOutside (linkCells left right tree) h finish ∧
      steps ≤ splayInstructionFactor * (searchDepth key (queries i) tree + 1) }
  have advance : plan.AdvancesWith heapLimit placement count
      (fun _ _ _ _ result => result.Within (initialTree.numNodes / 2)) := by
    intro i hi tree h entry current represented
    have depthBound : splayDepthBound tree ≤ initialTree.numNodes / 2 :=
      (splayDepthBound_le_numNodes tree).trans_eq
        (congrArg (fun nodes => nodes / 2) current.2.2)
    let launch : FunctionLaunch Implementation.program Implementation.splayId
        (splayDepthBound tree) heapLimit placement
        (Implementation.splay_args keys left right (root tree) (queries i)) h entry := {
      toFunctionCapacity := capacity.mono_depth depthBound
      arguments := splay_args_fits current.1.represented keysFit leftFit rightFit (queriesFit i hi)
      memory := represented }
    have pair := splay_workDepth_at key (queries i) tree
    obtain ⟨outcome, property, bounded, within⟩ :=
      launch.execute_le_within_of_rangePreserving (splay_total key (queries i) tree)
        (program_rangePreserving w) pair.depth pair.cost ⟨rfl, rfl, current.1⟩
        (nested := fun _ => ⟨rfl, rfl, current.1.represented⟩)
    obtain ⟨final, valueEq, finalRep, trace, frame⟩ := property
    refine ⟨outcome, final, ?_, ⟨valueEq, trace, frame,
      bounded.trans (splayInvocationBound_le key (queries i) tree)⟩,
      within.mono_depth depthBound capacity⟩
    exact ⟨⟨finalRep, trace.inorder_eq.symm ▸ current.1.unique,
        input.keysLeft, input.keysRight, input.leftRight⟩,
      trace.inorder_eq.trans current.2.1, trace.numNodes_eq.trans current.2.2⟩
  obtain ⟨chain, kept⟩ := plan.exists_history_with (initial := initialTree)
    ⟨input, rfl, rfl⟩ memory advance
  let history : SplayRunHistory heapLimit placement key keys left right queries count
      initialTree initialHeap initialEntry := {
    trees := chain.models
    heaps := chain.heaps
    entries := chain.entries
    targets := chain.targets
    steps := chain.steps
    initial_tree := chain.initial_model
    initial_heap := chain.initial_heap
    initial_entry := chain.initial_entry
    represented := fun i hi => (chain.valid i hi).1.represented
    memory := chain.memory
    inorder := fun i hi => (chain.valid i hi).2.1
    source := fun i hi => by
      simpa only [Implementation.splay, Implementation.splay_args, (chain.post i hi).1, plan]
        using chain.source i hi
    trace := fun i hi => (chain.post i hi).2.1
    frame := fun i hi => (chain.post i hi).2.2.1
    run := chain.run
    returned := fun i hi => by
      simpa only [(chain.post i hi).1] using chain.returned i hi
    resumed := chain.resumed
    instruction_bound := fun i hi => (chain.post i hi).2.2.2 }
  refine ⟨history, ?_, ?_, chain.heapAccesses_card_le kept⟩
  · simpa only [history.initial_tree] using
      sum_steps_le_log (trees := history.trees)
        (focus := fun i => searchFocus key (queries i) (history.trees i))
        (rotations := fun i => searchDepth key (queries i) (history.trees i))
        history.trace history.instruction_bound
  · simpa only [history.initial_tree] using
      sum_steps_add_potential_le (trees := history.trees)
        (focus := fun i => searchFocus key (queries i) (history.trees i))
        (rotations := fun i => searchDepth key (queries i) (history.trees i))
        history.trace history.instruction_bound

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
