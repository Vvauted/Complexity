/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget

/-!
# Measuring a successful function body from depth and cost certificates

A fixed-placement realization preserves the arena cursor even across calls
and in-place writes. The final heap is the one from the source execution.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {fn : Fin signatures.length}

/-- Price the given execution at its certified depth. Both bounds can depend
on the input and have independent preconditions. The two initialization
instructions are included in the price and excluded from the core steps. -/
theorem FunctionCostBound.arena_of_exec_covered
    {depthPre costPre : Env signatures[fn].params → Heap → Prop}
    {depth price : Env signatures[fn].params → Heap → Nat}
    (timeBound : FunctionCostBound program fn costPre price)
    (nesting : FunctionDepthBound program fn depthPre depth)
    {w : Nat} {args : Env signatures[fn].params} {h : Heap}
    {finish : Complexity.Language.State signatures[fn].params}
    {value : Value signatures[fn].result}
    (nested : depthPre args h) (priced : costPre args h)
    (positive : 0 < w) (cover : RangeClosedAt w program fn)
    (locals : EnvFits w args) (cells : HeapFits w h)
    (execution : Complexity.Language.Exec program (program.body fn) ⟨args, h⟩
      finish (.returned value)) (limit cursor : Nat) :
    ∃ steps, ∃ ready : ArenaReady execution w limit (depth args h) cursor cursor,
      ArenaExecutionCost ready steps ∧ steps + 2 ≤ price args h := by
  obtain ⟨_, realized, _⟩ := cover.realize positive locals cells execution
  have bounded := nesting args h nested realized
  obtain ⟨steps, cost⟩ := bounded.exists_cost
  exact ⟨steps, bounded.arenaReady limit cursor, cost.arena limit cursor,
    timeBound args h priced bounded cost⟩

/-- Measure with an existing full-table certificate. -/
theorem FunctionCostBound.arena_of_exec
    {depthPre costPre : Env signatures[fn].params → Heap → Prop}
    {depth price : Env signatures[fn].params → Heap → Nat}
    (timeBound : FunctionCostBound program fn costPre price)
    (nesting : FunctionDepthBound program fn depthPre depth)
    {w : Nat} {args : Env signatures[fn].params} {h : Heap}
    {finish : Complexity.Language.State signatures[fn].params}
    {value : Value signatures[fn].result}
    (nested : depthPre args h) (priced : costPre args h)
    (positive : 0 < w) (bodies : ∀ f, RangePreserving w (program.body f))
    (locals : EnvFits w args) (cells : HeapFits w h)
    (execution : Complexity.Language.Exec program (program.body fn) ⟨args, h⟩
      finish (.returned value)) (limit cursor : Nat) :
    ∃ steps, ∃ ready : ArenaReady execution w limit (depth args h) cursor cursor,
      ArenaExecutionCost ready steps ∧ steps + 2 ≤ price args h :=
  timeBound.arena_of_exec_covered nesting nested priced positive (.of_all bodies)
    locals cells execution limit cursor

/-- Convert a uniform budget to a core measurement for a successful return.
Only this execution needs to justify subtracting initialization. -/
theorem FunctionBudget.measured_of_exec_covered (budget : FunctionBudget program fn)
    {w : Nat} {args : Env signatures[fn].params} {h : Heap}
    {finish : Complexity.Language.State signatures[fn].params}
    {value : Value signatures[fn].result}
    (positive : 0 < w) (cover : RangeClosedAt w program fn)
    (locals : EnvFits w args) (cells : HeapFits w h)
    (execution : Complexity.Language.Exec program (program.body fn) ⟨args, h⟩
      finish (.returned value)) (limit cursor : Nat) :
    ArenaReturns program w limit budget.nesting.val (program.body fn)
      ⟨args, h⟩ cursor cursor (budget.price.val - 2) := by
  obtain ⟨steps, ready, cost, charge⟩ :=
    budget.price.property.arena_of_exec_covered budget.nesting.property trivial trivial
      positive cover locals cells execution limit cursor
  exact ⟨finish, .returned value, cursor, steps, execution, ready, cost,
    value, rfl, rfl, Nat.le_sub_of_add_le charge⟩

/-- Recover the core measurement with full-table range evidence. -/
theorem FunctionBudget.measured_of_exec (budget : FunctionBudget program fn)
    {w : Nat} {args : Env signatures[fn].params} {h : Heap}
    {finish : Complexity.Language.State signatures[fn].params}
    {value : Value signatures[fn].result}
    (positive : 0 < w) (bodies : ∀ f, RangePreserving w (program.body f))
    (locals : EnvFits w args) (cells : HeapFits w h)
    (execution : Complexity.Language.Exec program (program.body fn) ⟨args, h⟩
      finish (.returned value)) (limit cursor : Nat) :
    ArenaReturns program w limit budget.nesting.val (program.body fn)
      ⟨args, h⟩ cursor cursor (budget.price.val - 2) :=
  budget.measured_of_exec_covered positive (.of_all bodies) locals cells execution limit cursor

end Ram.LanguageCompiler
