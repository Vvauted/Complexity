/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionDepth
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Realization.Launch
import Complexity.Computability.Ram.Compiler.Language.Realization.RangeTactic

/-!
# Uniform instruction and nesting bounds for a source function

`function_budget%` derives two separate certificates for the same function.
Sequential calls add their instruction charges while reusing their frames.
The inferred price is conditional on a successful feasible execution.
`FunctionBudget.execute` requires source totality, range preservation for
the program, a represented launch and enough stack capacity.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A fixed body price and maximum nesting, each proved independently. -/
structure FunctionBudget {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length) where
  /-- Lowered body instructions, including initialization. -/
  price : FunctionPrice program fn
  /-- Internal call levels, excluding the entry frame. -/
  nesting : FunctionDepth program fn

/-- Infer both bounds, using previously proved function budgets for calls.
Each pass checks the actual call target and any required premises. -/
syntax "function_budget% " term:max term:max (" using " "[" term,+ "]")? : term

macro_rules
  | `(function_budget% $program $fn) =>
    `(FunctionBudget.mk (program := $program) (fn := $fn)
        (function_cost% $program $fn) (function_depth% $program $fn))
  | `(function_budget% $program $fn using [$callees,*]) => do
    let prices ← callees.getElems.mapM fun c => `(($c).price.property)
    let depths ← callees.getElems.mapM fun c => `(($c).nesting.property)
    `(FunctionBudget.mk (program := $program) (fn := $fn)
        (function_cost% $program $fn using [$prices,*])
        (function_depth% $program $fn using [$depths,*]))

namespace FunctionBudget

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {fn : Fin signatures.length}

/-- The full charge at the public entry, including the outer invocation and halt. -/
def steps (budget : FunctionBudget program fn) : Nat :=
  LocalCompiler.Function.callSteps (programControl program) (lowerFunc program fn)
    budget.price.val + 1

/-- Reuse the actual successful source execution of a range-preserving
program. No additional buffer access or intermediate word facts are needed. -/
theorem execute (budget : FunctionBudget program fn)
    {w depth heapLimit : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initial : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionLaunch program fn depth heapLimit placement args initial entry)
    (specification : FunctionTotal program fn pre post)
    (input : pre args initial)
    (bodies : ∀ f, RangePreserving w (program.body f) := by ram_source_ranges)
    (capacity : budget.nesting.val ≤ depth := by exact Nat.le_refl _) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initial entry,
      post args initial outcome.value outcome.heap ∧ outcome.result.steps ≤ budget.steps :=
  launch.execute_le_of_rangePreserving specification bodies
    budget.nesting.property budget.price.property input
    (capacity := fun _ _ => capacity)

end FunctionBudget

end Ram.LanguageCompiler
