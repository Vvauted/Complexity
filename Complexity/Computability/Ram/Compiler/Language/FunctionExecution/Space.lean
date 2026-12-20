/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution
import Complexity.Computability.Ram.Compiler.Local.Function.Memory

/-!
# Physical words touched by a fixed-placement invocation

The recorded instruction count includes the trampoline and halt. Depth evidence
identifies a measured invocation with the recorded body duration, independently
of any proposed time bound. The address interval covers shared and private
accesses, including temporary writes that leave no final change.
-/

namespace Ram.LanguageCompiler.FunctionExecution

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {w heapLimit depth : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initialHeap : Heap} {entry : Source.State w}

/-- Distinct addresses used by the actual preloaded call, excluding host setup. -/
def heapAccesses
    (outcome : FunctionExecution program fn heapLimit placement args initialHeap entry) :
    Finset (Word w) :=
  Ram.heapAccesses (lowerCode program fn) outcome.result.steps
    (LocalCompiler.Function.start (programControl program) heapLimit
      (envWords placement args) entry)

namespace Within

variable {outcome : FunctionExecution program fn heapLimit placement args initialHeap entry}

/-- Reuse a call at a common larger allowance when that stack also fits. -/
theorem mono_depth (evidence : outcome.Within depth) {larger : Nat} (le : depth ≤ larger)
    (capacity : FunctionCapacity program fn w larger heapLimit) : outcome.Within larger :=
  ⟨capacity, evidence.invocation.mono_depth le⟩

/-- The retained invocation has exactly the body duration recorded in the result. -/
theorem measured (evidence : outcome.Within depth) :
    Source.FunctionMeasuredExec (programControl program) (lowerProgram program) heapLimit depth
      (lowerFunc program fn) (envWords placement args) outcome.bodySteps entry
      (valueWords placement outcome.value) outcome.sourceFinish := by
  obtain ⟨steps, execution⟩ := evidence.invocation.exists_measured (programControl program)
  have same : steps = outcome.bodySteps :=
    Part.some_injective (execution.bodyTime_eq_some.symm.trans outcome.bodyTime)
  exact same ▸ execution

/-- Every touched word lies below the shared heap and stack boundary. -/
theorem heapAccesses_below (evidence : outcome.Within depth) {address : Word w}
    (member : address ∈ outcome.heapAccesses) :
    address.toNat < heapLimit + (depth + 1) * ABI.frameSize (programControl program) := by
  rw [heapAccesses, outcome.steps_eq] at member
  exact LocalCompiler.Function.heapAccesses_below (f := lowerFunc program fn)
    (compile_eq_some program fn) (lowerProgram_lookup program fn)
    evidence.capacity.codeCapacity evidence.capacity.stackCapacity evidence.measured member

/-- Transfer the depth cover to a recorded run at the same preloaded entry.
The runner equation identifies the entire result, including the duration. -/
theorem below_of_run (evidence : outcome.Within depth) {recorded : RunResult (Ram.State w)}
    (run : LocalCompiler.Function.runUntil (programControl program) (lowerProgram program) fn.val
      (contextSize signatures[fn].params) heapLimit (envWords placement args) entry = some recorded)
    {address : Word w}
    (member : address ∈ Ram.heapAccesses (lowerCode program fn) recorded.steps
      (LocalCompiler.Function.start (programControl program) heapLimit
        (envWords placement args) entry)) :
    address.toNat < heapLimit + (depth + 1) * ABI.frameSize (programControl program) := by
  rw [Option.some.inj (run.symm.trans outcome.run)] at member
  exact evidence.heapAccesses_below member

/-- Count each physical word once, including reused stack slots. -/
theorem heapAccesses_card_le (evidence : outcome.Within depth) :
    outcome.heapAccesses.card ≤
      heapLimit + (depth + 1) * ABI.frameSize (programControl program) := by
  rw [heapAccesses, outcome.steps_eq]
  exact LocalCompiler.Function.heapAccesses_card_le (f := lowerFunc program fn)
    (compile_eq_some program fn) (lowerProgram_lookup program fn)
    evidence.capacity.codeCapacity evidence.capacity.stackCapacity evidence.measured

end Within

end Ram.LanguageCompiler.FunctionExecution
