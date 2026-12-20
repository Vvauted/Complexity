/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Compiled
import Examples.Language.Splay.Amortized
import Examples.Language.SplayWorkDepth
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Space
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.CallInputs
import Complexity.Language.Tactic.Observations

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

/-- Launch one access at the common capacity for trees of the given size.
The charge and address evidence describe the same halted invocation. -/
theorem splay_execute_within {w heapLimit nodes : Nat} {placement : Nat → Ram.Word w}
    {key : Nat → Nat} {keys left right : Buffer .nat} {query : Nat} {tree : Tree Nat}
    {heap : Heap} {entry : Ram.Source.State w}
    (input : Input key keys left right tree heap) (size : tree.numNodes = nodes)
    (capacity : FunctionCapacity Implementation.program Implementation.splayId w
      (nodes / 2) heapLimit)
    (keysFit : keys.length < 2 ^ w) (leftFit : left.length < 2 ^ w)
    (rightFit : right.length < 2 ^ w) (queryFit : query < 2 ^ w)
    (memory : HeapRep placement heapLimit heap entry) :
    ∃ outcome : FunctionExecution Implementation.program Implementation.splayId heapLimit placement
        (Implementation.splay_args keys left right (root tree) query) heap entry,
      Post key keys left right query tree heap outcome.value outcome.heap ∧
      outcome.result.steps ≤ splayInstructionFactor * (searchDepth key query tree + 1) ∧
      outcome.Within (nodes / 2) := by
  have depthBound : splayDepthBound tree ≤ nodes / 2 :=
    (splayDepthBound_le_numNodes tree).trans_eq (congrArg (fun n => n / 2) size)
  let launch : FunctionLaunch Implementation.program Implementation.splayId
      (nodes / 2) heapLimit placement
      (Implementation.splay_args keys left right (root tree) query) heap entry := {
    toFunctionCapacity := capacity
    arguments := splay_args_fits input.represented keysFit leftFit rightFit queryFit
    memory := memory }
  obtain ⟨outcome, property, bounded, within⟩ :=
    (splay_workDepth_at key query tree).execute_covered_within launch
      (splay_total key query tree) ⟨rfl, rfl, input⟩
      (by with_observations [input] => ram_call_input)
      (.of_all (program_rangePreserving w)) depthBound
  exact ⟨outcome, property, bounded.trans (splayInvocationBound_le key query tree), within⟩

namespace Complete

variable {w heapLimit : Nat} {placement : Nat → Ram.Word w} {key : Nat → Nat}
  {keys left right : Buffer .nat} {queries : Nat → Nat} {count : Nat}
  {initial : Tree Nat} {heap : Heap} {entry : Ram.Source.State w}
  (history : SplayRunHistory heapLimit placement key keys left right queries count
    initial heap entry)

/-- Union of actual reads and writes, counting reused addresses only once. -/
def accesses : Finset (Ram.Word w) :=
  (Finset.range count).biUnion fun i =>
    Ram.heapAccesses (lowerCode Implementation.program Implementation.splayId) (history.steps i)
      (Ram.LocalCompiler.Function.start (programControl Implementation.program) heapLimit
        (envWords placement
          (Implementation.splay_args keys left right (root (history.trees i)) (queries i)))
        (history.entries i))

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
    obtain ⟨outcome, ⟨final, valueEq, finalRep, trace, frame⟩, bounded, within⟩ :=
      splay_execute_within current.1 current.2.2 capacity keysFit leftFit rightFit
        (queriesFit i hi) represented
    refine ⟨outcome, final, ?_, ⟨valueEq, trace, frame, bounded⟩, within⟩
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

end Complete

/-- Consecutive actual runner invocations admit the logarithmic amortized
bound. Only initial representation and explicit word/code/stack capacities are
assumed. Each invocation uses `splay_execute_within`.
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
  obtain ⟨history, _, telescoping, _⟩ :=
    Complete.run_with_space key keys left right queries count initialTree input capacity
      keysFit leftFit rightFit queriesFit initialEntry memory
  exact ⟨history, telescoping⟩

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
  obtain ⟨history, uniform, _, _⟩ :=
    Complete.run_with_space key keys left right queries count initialTree input capacity
      keysFit leftFit rightFit queriesFit initialEntry memory
  exact ⟨history, uniform⟩

end Complexity.Language.Examples.Splay
