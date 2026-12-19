/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.LinkedListAllocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Amortized
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Space

/-!
# Repeated preloaded list construction

Each request supplies a new head. The next preloaded invocation uses the
returned root and the actual extended arena. Argument preparation and the
external driver are outside the measured runs.
-/

namespace Complexity.Language.Examples.LinkedList.Batch

open Ram.LanguageCompiler NativeConstruction.Source

/-- Logical contents and the two distinct allocation coordinates. -/
structure Model where
  values : List Nat
  root : Option (NodeRef .nat)
  objects : Nat
  cursor : Nat

/-- A fresh node takes the next object identifier and three physical words. -/
def plan : ArenaSeries NativeConstruction.Source.program Model Nat where
  slot _ := prependId
  args m head := prepend_args head m.root
  expected m _ := some (⟨m.objects⟩ : NodeRef .nat)
  next m head := ⟨head :: m.values, some ⟨m.objects⟩, m.objects + 1, m.cursor + 3⟩

variable {w limit : Nat}

/-- Match the current logical root and both allocation coordinates to memory. -/
def Matches (m : Model) (s : Session.State w limit) : Prop :=
  (Representation.list .nat).Rel m.values m.root s.heap ∧
  s.heap.objects.size = m.objects ∧ s.cursor = m.cursor

/-- Check the payload and available arena at this request. -/
def allowed (w limit : Nat) (m : Model) (head : Nat) : Prop :=
  head < 2 ^ w ∧ m.cursor + 3 ≤ limit

/-- Reuse the exact compiled wrapper execution, including its constructor call. -/
theorem push (capacity : FunctionCapacity NativeConstruction.Source.program prependId w 1 limit)
    (m : Model) (head : Nat) (s : Session.State w limit)
    (initial : Matches m s) (legal : allowed w limit m head) :
    ∃ call : plan.Call m head s, Matches (plan.next m head) call.next ∧
      call.outcome.result.steps ≤ prependSteps ∧ call.depth + 1 ≤ 2 := by
  obtain ⟨seen, count, cursor⟩ := initial
  have launch : FunctionArenaLaunch NativeConstruction.Source.program prependId 1 limit
      s.placement (prepend_args head m.root) s.heap s.cursor s.entry :=
    ⟨capacity,
      EnvFits.cons (τ := .nat)
        (EnvFits.cons (τ := .option (.node .nat)) (EnvFits.empty w) m.root
          (ValueFits.option_node capacity.positive m.root)) head legal.1,
      Env.Rooted.cons (τ := .nat)
        (Env.Rooted.cons (τ := .option (.node .nat)) (Env.Rooted.empty s.heap)
          m.root (Representation.list_rooted seen)) head trivial,
      s.arena⟩
  obtain ⟨out, represented, allocated, root, _, _, advanced, _, steps⟩ :=
    prepend_execute head m.values m.root seen launch (cursor ▸ legal.2)
  have returned : out.value = some (⟨m.objects⟩ : NodeRef .nat) := by
    rw [root, ← count]
    rfl
  refine ⟨⟨1, launch, out, returned⟩, ⟨?_, ?_, ?_⟩, steps.le, le_rfl⟩
  · rw [returned] at represented
    exact represented
  · change out.heap.objects.size = m.objects + 1
    rw [allocated, Heap.cons_size, count]
  · exact advanced.trans (congrArg (· + 3) cursor)

/-- Source evaluations, represented output, time and cumulative distinct words
for the same arbitrary legal schedule, including the empty schedule. -/
theorem execute (capacity : FunctionCapacity NativeConstruction.Source.program prependId w 1 limit)
    {m : Model} {s : Session.State w limit} {heads : List Nat}
    (initial : Matches m s) (legal : plan.Legal (allowed w limit) m heads) :
    ∃ final steps accesses frames, plan.Run m s heads final steps accesses frames ∧
      plan.Eval m s.heap heads final.heap ∧ Matches (plan.finish m heads) final ∧
      steps ≤ heads.length * prependSteps ∧ frames ≤ 2 ∧
      accesses.card ≤ limit + 2 * Ram.ABI.frameSize (programControl NativeConstruction.Source.program) := by
  obtain ⟨final, steps, accesses, frames, run, done, time, peak⟩ :=
    plan.run_bound (cap := 2) (fun _ _ => prependSteps) (push capacity) initial legal
  rw [ArenaSeries.charges_const] at time
  exact ⟨_, _, _, _, run, run.source, done, time, peak,
    run.heapAccesses_card_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ peak) _)⟩

end Complexity.Language.Examples.LinkedList.Batch
