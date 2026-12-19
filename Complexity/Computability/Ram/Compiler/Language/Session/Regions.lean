/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Space.Regions

/-!
# Reusing a heap prefix and a high stack across invocations

A session needs the small arena at the actual next entry and a common set of
addresses for the entire trace. Per-call bounds on footprint cardinality alone
do not supply either fact. Both allocating and fixed-placement calls use the
existing stack relocation theorem and return a full typed execution.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {w heapLimit H cursor : Nat} {placement : Nat → Word w}
variable {heap : Heap} {entry : Source.State w}

/-- Restrict the safety limit of a represented arena. The last reserved word
bounds each nonempty object. Empty objects have no such word, so their base
addresses must separately satisfy the endpoint condition of `Source.ArrayAt`. -/
theorem ArenaRep.restrict_limit (arena : ArenaRep placement cursor heapLimit heap entry)
    (reserved : cursor ≤ H) (separated : H ≤ heapLimit)
    (empty : ∀ id object, heap.objects[id]? = some object →
      (heapObjectWords placement object).size = 0 → (placement id).toNat ≤ H) :
    ArenaRep placement cursor H heap entry := by
  refine ⟨⟨?_, arena.heapRep.fit, arena.heapRep.disjoint, arena.heapRep.backward⟩,
    arena.cursor_pos, reserved, separated.trans_lt arena.limit_lt,
    arena.cursor_eq, arena.storedReserved⟩
  intro id object found
  have stored := arena.heapRep.stored found
  refine ⟨stored.1, ?_⟩
  have bound := stored.2
  simp only [Array.length_toList] at bound ⊢
  cases size : (heapObjectWords placement object).size with
  | zero => exact empty id object found size
  | succ n =>
      rw [size] at bound
      have last := (arena.storedReserved found n (by rw [size]; exact Nat.lt_succ_self _)).2
      have fits := bound.trans_lt arena.limit_lt
      rw [arrayAddr_toNat (base := placement id) (i := n) (by omega)] at last
      omega

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {fn : Fin signatures.length} {depth : Nat} {args : Env signatures[fn].params}

/-- The actual returned memory can launch another call in the small arena.
Every address touched, including temporary storage, lies in the heap prefix
or the real stack interval at the public separator. -/
structure FunctionArenaExecution.InRegions
    (outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry)
    (H : Nat) : Prop where
  arena : ArenaRep outcome.finalPlacement outcome.cursor H outcome.heap outcome.nextEntry
  accesses : outcome.heapAccesses ⊆ Ram.addressInterval w 0 H ∪
    Ram.addressInterval w heapLimit ((depth + 1) * ABI.frameSize (programControl program))

/-- Run a measured body with a small heap certificate at the actual stack base.
The returned value, heap, cursor and exact body count are those of the measured
execution. The complete count follows from `outcome.steps_eq`. -/
theorem ArenaExecutionCost.execute_regions
    {finish : Complexity.Language.State signatures[fn].params}
    {value : Value signatures[fn].result} {finalCursor steps : Nat}
    {execution : Complexity.Language.Exec program (program.body fn)
      ⟨args, heap⟩ finish (.returned value)}
    {ready : ArenaReady execution w H depth cursor finalCursor}
    (cost : ArenaExecutionCost ready steps)
    (capacity : FunctionCapacity program fn w depth heapLimit)
    (separated : H ≤ heapLimit) (fits : EnvFits w args) (rooted : args.Rooted heap)
    (arena : ArenaRep placement cursor H heap entry) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      outcome.value = value ∧ outcome.heap = finish.heap ∧ outcome.cursor = finalCursor ∧
      outcome.bodySteps = steps + 2 ∧ outcome.InRegions H := by
  obtain ⟨small, returned, memory, final, counted⟩ :=
    cost.execute ⟨capacity.mono_heap separated, fits, rooted, arena⟩
  obtain ⟨outcome, valueEq, heapEq, _, cursorEq, _, next, accesses⟩ :=
    small.raise_stack capacity separated
  have same := (outcome.invocation.deterministic small.invocation).1
  exact ⟨outcome, valueEq.trans returned, heapEq.trans memory, cursorEq.trans final,
    same.trans counted, next, accesses⟩

/-- Realize a fixed-placement call in a reusable arena. The function may write
existing objects. Its independent source contract applies via `outcome.post`.
The body bound already includes initialization, so only the outer call and halt
are added. Taking `H = heapLimit` also works for a full-size arena. -/
theorem FunctionRealizable.execute_regions
    {feasible costPre : Env signatures[fn].params → Heap → Prop}
    {bound : Env signatures[fn].params → Heap → Nat}
    (realizable : FunctionRealizable program w depth fn feasible)
    (bounded : FunctionCostBound program fn costPre bound)
    (allowed : feasible args heap) (priced : costPre args heap)
    (capacity : FunctionCapacity program fn w depth heapLimit)
    (separated : H ≤ heapLimit) (fits : EnvFits w args) (rooted : args.Rooted heap)
    (arena : ArenaRep placement cursor H heap entry) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      outcome.cursor = cursor ∧ outcome.InRegions H ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound args heap) + 1 := by
  obtain ⟨finish, value, execution⟩ := realizable args heap allowed
  obtain ⟨steps, cost⟩ := execution.exists_cost
  obtain ⟨outcome, _, _, final, counted, regions⟩ :=
    (cost.arena H cursor).execute_regions capacity separated fits rooted arena
  refine ⟨outcome, final, regions, ?_⟩
  rw [outcome.steps_eq, counted]
  exact Nat.add_le_add_right
    (LocalCompiler.Function.callSteps_mono _ _ (bounded args heap priced execution cost)) 1

end Ram.LanguageCompiler
