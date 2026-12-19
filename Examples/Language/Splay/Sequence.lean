/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Compiled
import Examples.Language.Splay.Amortized
import Complexity.Computability.Ram.Compiler.Language.CallSeries

/-!
# Amortized bounds for consecutive actual RAM splay calls

The history records equations of the existing unbounded function runner. Each
next invocation uses the previous result's entire actual memory and I/O state,
including private stack contents, and the returned mathematical root. It is
not a second interpreter or a sum of independently reset executions.

The sequence theorem constructs this history from shared typed execution
outcomes. Its instruction bounds are conclusions of those actual calls, not an
assumed price for mathematical rotations. Telescoping retains the initial and
final logarithmic potentials. The fixed stack capacity is a conservative bound
uniform over all trees with the initial node count. This is a sufficient launch
condition, not a separate theorem about exact peak or reachable live storage.

The invocation boundary is the existing preloaded function trampoline. Every
call includes its call/return and halt instructions. Host scheduling, supplying
query words and initial data loading remain outside that boundary; no memory
copy or hidden heap reset is performed by the state projection.
-/

namespace Complexity.Language.Examples.Splay

open BufferTree Ram.LanguageCompiler

/-- A sufficient address envelope for every access to a tree of this size.
The nesting allowance follows two-level recursive descent, independently of
the instruction bound. It is not a bit-space or exact live-storage bound. -/
def splaySequenceCapacity (heapLimit nodes : Nat) : Nat :=
  heapLimit + (nodes / 2 + 1) *
    Ram.ABI.frameSize (programControl Implementation.program)

/-- Witnesses of actual calls, with source meaning and target state linked at
every index. The functions beyond `count` carry no execution requirement.
This is a record of existing runner equations, not an execution semantics. -/
structure SplayRunHistory {w : Nat} (heapLimit : Nat) (placement : Nat → Ram.Word w)
    (key : Nat → Nat) (keys left right : Buffer .nat) (queries : Nat → Nat) (count : Nat)
    (initialTree : Tree Nat) (initialHeap : Heap) (initialEntry : Ram.Source.State w) where
  /-- Mathematical trees represented by the actual heap states. -/
  trees : Nat → Tree Nat
  /-- Source heaps at the successive call boundaries. -/
  heaps : Nat → Heap
  /-- Actual data used to launch each existing function trampoline. -/
  entries : Nat → Ram.Source.State w
  /-- Actual halted RAM states returned by the runner. -/
  targets : Nat → Ram.State w
  /-- Actual complete invocation counts returned by that same runner. -/
  steps : Nat → Nat
  initial_tree : trees 0 = initialTree
  initial_heap : heaps 0 = initialHeap
  initial_entry : entries 0 = initialEntry
  represented : ∀ i, i ≤ count → Rep key keys left right (heaps i) (trees i)
  memory : ∀ i, i ≤ count → HeapRep placement heapLimit (heaps i) (entries i)
  inorder : ∀ i, i ≤ count → (trees i).inorder = initialTree.inorder
  source : ∀ i, i < count →
    Implementation.splay keys left right (root (trees i)) (queries i) (heaps i) =
      Part.some (.ok (root (trees (i + 1))), heaps (i + 1))
  trace : ∀ i, i < count →
    SplayTrace (searchFocus key (queries i) (trees i)) (trees i) (trees (i + 1))
      (searchDepth key (queries i) (trees i))
  frame : ∀ i, i < count →
    Heap.PreservesOutside (linkCells left right (trees i)) (heaps i) (heaps (i + 1))
  run : ∀ i, i < count →
    Ram.LocalCompiler.Function.runUntil (programControl Implementation.program)
        (lowerProgram Implementation.program) Implementation.splayId.val
        (contextSize
          (Implementation.signatures[Implementation.splayId.val]' Implementation.splayId.isLt).params)
        heapLimit
        (envWords placement
          (Implementation.splay_args keys left right (root (trees i)) (queries i))) (entries i) =
      some ⟨targets i, steps i, .halted⟩
  returned : ∀ i, i < count →
    Ram.LocalCompiler.Function.returnedValues 1 (targets i) =
      valueWords placement (τ := .nat) (root (trees (i + 1)))
  resumed : ∀ i, i < count → entries (i + 1) = Ram.Source.State.ofRam (targets i)
  instruction_bound : ∀ i, i < count →
    steps i ≤ splayInstructionFactor * (searchDepth key (queries i) (trees i) + 1)

/-- Consecutive actual runner invocations admit the logarithmic amortized
bound. Only initial representation and explicit word/code/stack capacities are
assumed; every per-access instruction bound is proved by `splay_execute`.
The initial potential is charged and final potential retained, including for
empty trees and zero accesses. -/
theorem splay_sequence_runUntil {w heapLimit : Nat} {placement : Nat → Ram.Word w}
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
      ((∑ i ∈ Finset.range count, history.steps i : Nat) : ℝ) +
          (splayInstructionFactor : ℝ) * potential (history.trees count) ≤
        (splayInstructionFactor : ℝ) * ((count : ℝ) *
          (3 * Real.logb 2 ((initialTree.numNodes + 1 : Nat) : ℝ) + 2) +
          potential initialTree) := by
  let plan : CallSeries Implementation.program Implementation.splayId (Tree Nat) := {
    args := fun i tree => Implementation.splay_args keys left right (root tree) (queries i)
    valid := fun tree h => Input key keys left right tree h ∧
      tree.inorder = initialTree.inorder ∧ tree.numNodes = initialTree.numNodes
    post := fun i tree h value next finish steps =>
      value = root next ∧
      SplayTrace (searchFocus key (queries i) tree) tree next (searchDepth key (queries i) tree) ∧
      Heap.PreservesOutside (linkCells left right tree) h finish ∧
      steps ≤ splayInstructionFactor * (searchDepth key (queries i) tree + 1) }
  have advance : plan.Advances heapLimit placement count := by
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
    obtain ⟨outcome, ⟨final, valueEq, finalRep, trace, frame⟩, _, bounded⟩ :=
      splay_execute key keys left right (queries i) tree current.1 launch
    refine ⟨outcome, final, ?_, valueEq, trace, frame, bounded⟩
    exact ⟨⟨finalRep, trace.inorder_eq.symm ▸ current.1.unique,
        input.keysLeft, input.keysRight, input.leftRight⟩,
      trace.inorder_eq.trans current.2.1, trace.numNodes_eq.trans current.2.2⟩
  obtain ⟨chain⟩ := plan.exists_history (initial := initialTree)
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
  refine ⟨history, ?_⟩
  have bound := sum_steps_add_potential_le
    (trees := history.trees)
    (focus := fun i => searchFocus key (queries i) (history.trees i))
    (rotations := fun i => searchDepth key (queries i) (history.trees i))
    (steps := history.steps) (m := count) (K := splayInstructionFactor)
    history.trace history.instruction_bound
  simpa only [history.initial_tree] using bound

/-- A shape-uniform total instruction bound for the constructed actual RAM
history. The initial tree contributes its `n log₂ (n + 1)` credit; final credit
is nonnegative and discarded. No per-call cost assumption is an input. -/
theorem splay_sequence_runUntil_log {w heapLimit : Nat} {placement : Nat → Ram.Word w}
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
            Real.logb 2 ((initialTree.numNodes + 1 : Nat) : ℝ)) := by
  obtain ⟨history, _⟩ := splay_sequence_runUntil key keys left right queries count initialTree
    input capacity keysFit leftFit rightFit queriesFit initialEntry memory
  refine ⟨history, ?_⟩
  have bound := sum_steps_le_log
    (trees := history.trees)
    (focus := fun i => searchFocus key (queries i) (history.trees i))
    (rotations := fun i => searchDepth key (queries i) (history.trees i))
    (steps := history.steps) (m := count) (K := splayInstructionFactor)
    history.trace history.instruction_bound
  simpa only [history.initial_tree] using bound

end Complexity.Language.Examples.Splay
