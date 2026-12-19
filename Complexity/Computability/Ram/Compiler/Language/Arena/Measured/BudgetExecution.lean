/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Depth
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionBudget

/-!
# Running a fixed-heap function budget in a preloaded arena

The source contract supplies a successful return. Range preservation lets the
budget price that execution without moving the arena cursor. In-place writes
are reflected in the actual final heap.
-/

namespace Ram.LanguageCompiler.FunctionBudget

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {fn : Fin signatures.length}

/-- Publish the initialized body bound and full invocation bound for the same
halted call. A larger launch depth preserves the measured instruction count. -/
theorem execute_arena_covered (budget : FunctionBudget program fn)
    {w depth heapLimit cursor : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initial : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args initial cursor entry)
    (specification : FunctionTotal program fn pre post)
    (input : pre args initial)
    (cover : RangeClosedAt w program fn := by ram_source_ranges_at)
    (capacity : budget.nesting.val ≤ depth := by exact Nat.le_refl _) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args initial entry,
      post args initial outcome.value outcome.heap ∧ outcome.cursor = cursor ∧
      initial.ShapeExtends outcome.heap ∧ outcome.bodySteps ≤ budget.price.val ∧
      outcome.result.steps ≤ budget.steps := by
  obtain ⟨finish, value, execution, _⟩ := specification args initial input
  obtain ⟨steps, ready, cost, charge⟩ :=
    budget.price.property.arena_of_exec_covered budget.nesting.property trivial trivial
      launch.positive cover launch.arguments launch.arena.heapRep.heapFits execution heapLimit cursor
  obtain ⟨outcome, same, result, bounds⟩ :=
    ArenaMeasured.execute_le_of_bound (P := fun _ _ c => c = cursor) (bound := budget.price.val)
      ⟨finish, .returned value, cursor, steps, execution, ready.mono_depth capacity,
        cost.mono_depth capacity, value, rfl, charge, rfl⟩
      specification launch input
  exact ⟨outcome, result, same, bounds⟩

/-- The same launch under the stronger full-table premise. -/
theorem execute_arena (budget : FunctionBudget program fn)
    {w depth heapLimit cursor : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {initial : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args initial cursor entry)
    (specification : FunctionTotal program fn pre post)
    (input : pre args initial)
    (bodies : ∀ f, RangePreserving w (program.body f) := by ram_source_ranges)
    (capacity : budget.nesting.val ≤ depth := by exact Nat.le_refl _) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args initial entry,
      post args initial outcome.value outcome.heap ∧ outcome.cursor = cursor ∧
      initial.ShapeExtends outcome.heap ∧ outcome.bodySteps ≤ budget.price.val ∧
      outcome.result.steps ≤ budget.steps :=
  budget.execute_arena_covered launch specification input (.of_all bodies) capacity

end Ram.LanguageCompiler.FunctionBudget
