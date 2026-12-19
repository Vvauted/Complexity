/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution

/-!
# Sharing the input to a compiled function's contracts

The source contract, finite-word realizability and conditional cost theorem
may have different hypotheses. At a particular launch, use the source input
once and derive the two remaining premises at those arguments and that heap.
-/

namespace Ram.LanguageCompiler.FunctionLaunch

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {fn : Fin signatures.length} {w depth heapLimit : Nat} {placement : Nat → Word w}
variable {args : Env signatures[fn].params} {initialHeap : Heap} {entry : Source.State w}
variable {pre feasible costPre : Env signatures[fn].params → Heap → Prop}
variable {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
variable {bound : Env signatures[fn].params → Heap → Nat}

/-- Invoke three independent contracts at a shared input. By default, feasibility
uses the source precondition alone or followed by the launch's argument ranges
in parameter order. The cost precondition can reuse either premise or be `True`.
Supply `ready` or `priced` for other implications at this input, including any
additional range proofs. Both conclusions describe the same halted execution. -/
theorem execute_le
    (launch : FunctionLaunch program fn depth heapLimit placement args initialHeap entry)
    (specification : FunctionTotal program fn pre post)
    (realizable : FunctionRealizable program w depth fn feasible)
    (timeBound : FunctionCostBound program fn costPre bound)
    (input : pre args initialHeap)
    (ready : pre args initialHeap → EnvFits w args → feasible args initialHeap := by
      intro h fits
      first
      | exact @h
      | exact True.intro
      | simpa only [EnvFits.cons_iff, EnvFits.empty, ValueFits, and_true, true_and, and_assoc]
          using And.intro @h @fits)
    (priced : pre args initialHeap → feasible args initialHeap → costPre args initialHeap := by
      intro h hf
      first | exact @h | exact @hf | exact True.intro) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initialHeap entry,
      post args initialHeap outcome.value outcome.heap ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound args initialHeap) + 1 := by
  have hf := ready input launch.arguments
  exact realizable.execute_le specification timeBound launch hf input (priced input hf)

end Ram.LanguageCompiler.FunctionLaunch
