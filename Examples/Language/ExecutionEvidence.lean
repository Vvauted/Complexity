/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution.Space

/-!
# Depth evidence at fixed-placement call boundaries

These clients count distinct physical addresses without a time contract.
Each rejected application is paired with a successful one at the same goal.
-/

namespace Examples.Language.ExecutionEvidence

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {w depth heapLimit : Nat} {placement : Nat → Ram.Word w}
    {args : Env signatures[fn].params} {initialHeap : Heap} {entry : Ram.Source.State w}
    {feasible pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}

/-- Feasibility alone cannot supply an independent source precondition. -/
theorem untimed (realizable : FunctionRealizable program w depth fn feasible)
    (specification : FunctionTotal program fn pre post)
    (launch : FunctionLaunch program fn depth heapLimit placement args initialHeap entry)
    (ready : feasible args initialHeap) (input : pre args initialHeap) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initialHeap entry,
      post args initialHeap outcome.value outcome.heap ∧
      outcome.heapAccesses.card ≤
        heapLimit + (depth + 1) * Ram.ABI.frameSize (programControl program) := by
  suffices call :
      ∃ outcome : FunctionExecution program fn heapLimit placement args initialHeap entry,
      post args initialHeap outcome.value outcome.heap ∧ outcome.Within depth by
    obtain ⟨outcome, property, evidence⟩ := call
    exact ⟨outcome, property, evidence.heapAccesses_card_le⟩
  fail_if_success
    clear input
    apply realizable.execute_within specification launch ready
    all_goals assumption
  apply realizable.execute_within specification launch ready
  all_goals assumption

/-- Enlarging the allowance requires both the order proof and capacity at
the new depth. The original capacity only covers the original allowance. -/
theorem largerAllowance
    (outcome : FunctionExecution program fn heapLimit placement args initialHeap entry)
    (evidence : outcome.Within depth) {larger : Nat} (le : depth ≤ larger)
    (capacity : FunctionCapacity program fn w larger heapLimit) :
    ∀ address ∈ outcome.heapAccesses,
      address.toNat < heapLimit + (larger + 1) * Ram.ABI.frameSize (programControl program) := by
  suffices lifted : outcome.Within larger from fun _ member => lifted.heapAccesses_below member
  fail_if_success exact evidence.mono_depth le evidence.capacity
  fail_if_success
    clear le
    apply evidence.mono_depth (capacity := capacity)
    all_goals assumption
  apply evidence.mono_depth (capacity := capacity)
  all_goals assumption

/-- The next call inherits the full actual memory and the stack allowance.
Its own execution supplies the footprint even when both calls use the same code. -/
theorem resumed
    (first : FunctionExecution program fn heapLimit placement args initialHeap entry)
    (evidence : first.Within depth) (next : Env signatures[fn].params)
    (fits : EnvFits w next) (realizable : FunctionRealizable program w depth fn feasible)
    (specification : FunctionTotal program fn pre post)
    (ready : feasible next first.heap) (input : pre next first.heap) :
    ∃ second : FunctionExecution program fn heapLimit placement next first.heap first.nextEntry,
      post next first.heap second.value second.heap ∧
      second.heapAccesses.card ≤
        heapLimit + (depth + 1) * Ram.ABI.frameSize (programControl program) := by
  have launch :
      FunctionLaunch program fn depth heapLimit placement next first.heap first.nextEntry := by
    fail_if_success
      clear fits
      refine ⟨evidence.capacity, ?_, first.memory⟩
      assumption
    exact ⟨evidence.capacity, fits, first.memory⟩
  obtain ⟨second, property, actual⟩ :=
    realizable.execute_within specification launch ready input
  refine ⟨second, property, ?_⟩
  fail_if_success exact evidence.heapAccesses_card_le
  exact actual.heapAccesses_card_le

end Examples.Language.ExecutionEvidence
