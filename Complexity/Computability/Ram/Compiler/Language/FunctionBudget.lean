/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionDepth
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Realization.Launch
import Complexity.Computability.Ram.Compiler.Language.Realization.ReachableTactic
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Uniform instruction and nesting bounds for a source function

`function_budget%` derives two separate certificates for the same function.
Sequential calls add their instruction charges while reusing their frames.
The inferred price is conditional on a successful feasible execution.
`FunctionBudget.execute` requires source totality, range preservation for
the program, a represented launch and enough stack capacity. Use
`execute_covered` to check only a call-closed part of the table.
The corresponding `execute_within` and `execute_covered_within` retain
the capacity and invocation for the same outcome at the launch depth.

For a conditional or input-dependent pair, use
`FunctionWorkDepth.execute_covered_within` with the source and resource
inputs for the launched arguments and heap.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Apply a paired bound to one preloaded invocation. The source contract
supplies termination. The resource input and capacity comparison are needed
only at this entry. The default resource input uses a matching local proof
or discharges `True`. The work charge includes the outer call and halt,
and the outcome retains the original launch allowance. -/
theorem FunctionWorkDepth.execute_covered_within {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {resourcePre : Env signatures[fn].params → Heap → Prop}
    {work levels : Env signatures[fn].params → Heap → Nat}
    (pair : FunctionWorkDepth program fn resourcePre work levels)
    {w depth heapLimit : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initial : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionLaunch program fn depth heapLimit placement args initial entry)
    (specification : FunctionTotal program fn pre post)
    (input : pre args initial)
    (resourceInput : resourcePre args initial := by first | assumption | exact True.intro)
    (cover : RangeClosedAt w program fn := by ram_source_ranges_at)
    (capacity : levels args initial ≤ depth := by exact Nat.le_refl _) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initial entry,
      post args initial outcome.value outcome.heap ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (work args initial) + 1 ∧
      outcome.Within depth := by
  have realizable : FunctionRealizable program w depth fn
      (fun xs heap => pre xs heap ∧ resourcePre xs heap ∧ levels xs heap ≤ depth ∧
        EnvFits w xs ∧ HeapFits w heap) := by
    intro xs heap ⟨legal, priced, fits, locals, cells⟩
    obtain ⟨finish, value, execution, _⟩ := specification xs heap legal
    obtain ⟨_, realized, _⟩ := cover.realize launch.positive locals cells execution
    exact ⟨finish, value, (pair.depth xs heap priced realized).mono_depth fits⟩
  exact realizable.execute_le_within specification pair.cost launch
    ⟨input, resourceInput, capacity, launch.arguments, launch.memory.heapFits⟩ input resourceInput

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

/-- Use a uniform budget as a paired callee bound on all inputs.
Work includes initialization and depth excludes the outer frame. -/
theorem property (budget : FunctionBudget program fn) :
    FunctionWorkDepth program fn (fun _ _ => True)
      (fun _ _ => budget.price.val) (fun _ _ => budget.nesting.val) :=
  ⟨budget.price.property, budget.nesting.property⟩

/-- Use `budget.named work depth` to express a uniform budget in the caller's
notation. The same work and internal depth apply to every argument and heap.
Both equalities default to `rfl`. Supply proofs for other equal expressions.
For larger allowances use `FunctionWorkDepth.mono_bound`. These bounds apply
to successful realizations and do not establish source totality. -/
theorem named (budget : FunctionBudget program fn) (work depth : Nat)
    (price_eq : budget.price.val = work := by rfl)
    (depth_eq : budget.nesting.val = depth := by rfl) :
    FunctionWorkDepth program fn (fun _ _ => True)
      (fun _ _ => work) (fun _ _ => depth) := by
  subst work depth
  exact budget.property

/-- The full charge at the public entry, including the outer invocation and halt. -/
def steps (budget : FunctionBudget program fn) : Nat :=
  LocalCompiler.Function.callSteps (programControl program) (lowerFunc program fn)
    budget.price.val + 1

/-- Execute a fixed budget with range evidence rooted at this entry.
The target program and all its code and memory obligations stay intact. -/
theorem execute_covered_within (budget : FunctionBudget program fn)
    {w depth heapLimit : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initial : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionLaunch program fn depth heapLimit placement args initial entry)
    (specification : FunctionTotal program fn pre post)
    (input : pre args initial)
    (cover : RangeClosedAt w program fn := by ram_source_ranges_at)
    (capacity : budget.nesting.val ≤ depth := by exact Nat.le_refl _) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initial entry,
      post args initial outcome.value outcome.heap ∧
      outcome.result.steps ≤ budget.steps ∧ outcome.Within depth :=
  budget.property.execute_covered_within launch specification input trivial cover capacity

/-- Project the postcondition and fixed instruction bound from `execute_covered_within`. -/
theorem execute_covered (budget : FunctionBudget program fn)
    {w depth heapLimit : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initial : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionLaunch program fn depth heapLimit placement args initial entry)
    (specification : FunctionTotal program fn pre post)
    (input : pre args initial)
    (cover : RangeClosedAt w program fn := by ram_source_ranges_at)
    (capacity : budget.nesting.val ≤ depth := by exact Nat.le_refl _) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initial entry,
      post args initial outcome.value outcome.heap ∧ outcome.result.steps ≤ budget.steps := by
  obtain ⟨outcome, property, bounded, _⟩ :=
    budget.execute_covered_within launch specification input cover capacity
  exact ⟨outcome, property, bounded⟩

/-- Reuse the actual successful source execution of a range-preserving
program. No additional buffer access or intermediate word facts are needed. -/
theorem execute_within (budget : FunctionBudget program fn)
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
      post args initial outcome.value outcome.heap ∧
      outcome.result.steps ≤ budget.steps ∧ outcome.Within depth :=
  budget.execute_covered_within launch specification input (.of_all bodies) capacity

/-- Project the postcondition and fixed instruction bound from `execute_within`. -/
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
      post args initial outcome.value outcome.heap ∧ outcome.result.steps ≤ budget.steps := by
  obtain ⟨outcome, property, bounded, _⟩ :=
    budget.execute_within launch specification input bodies capacity
  exact ⟨outcome, property, bounded⟩

end FunctionBudget

end Ram.LanguageCompiler
