/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.LinkedListCompiled
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionExecution
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Loop
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.LocalsTactic

/-!
# Measuring an allocating range

The existing `RangeNative.prependRange` allocates one list node per iteration.
We reuse the inferred guard and body bounds and the actual imported constructor.
The resource invariant records the current cursor and the running locals. The
independent source refinement supplies the mathematical list at the same final
heap, so no resource proof needs to traverse the shared tail.
-/

namespace Complexity.Language.Examples.LinkedList.NativeRange

open Ram.LanguageCompiler
open RangeNative.Source.prependRange_loop1

/-- Running locals expose the current result handle. Each completed round has
reserved exactly three words, independent of the length of the original tail. -/
def running (count head : Nat) (tail : Option (NodeRef .nat)) (base i : Nat)
    (locals : Locals) (_ : Heap) (cursor : Nat) : Prop :=
  ∃ current, locals = entry (i, current, count, head, tail, ()) ∧ cursor = base + 3 * i

/-- The measured loop keeps the linear bound from the existing component
certificates and reaches the end with the exact cumulative reservation. -/
theorem prependRange_loop_measured {w heapLimit cursor : Nat}
    (count head : Nat) (tail : Option (NodeRef .nat)) (heap : Heap)
    (positive : 0 < w) (countFits : count < 2 ^ w) (headFits : head < 2 ^ w)
    (space : cursor + 3 * count ≤ heapLimit) :
    ArenaMeasured RangeNative.Source.program w heapLimit 1 Code
      (fun finish control finalCursor steps =>
        (control = .normal ∧
          running count head tail cursor count (View finish.locals) finish.heap finalCursor) ∧
        steps ≤ StmtCostBound.whileLinearBound prependRangeGuardCost.val
          prependRangeBodyCost.val count)
      ⟨View.symm (entry (0, tail, count, head, tail, ())), heap⟩ cursor := by
  refine ArenaMeasured.while_count View count (running count head tail cursor)
    prependRangeGuardCost.val prependRangeBodyCost.val ?_ ?_ (Nat.zero_le count) ?_
  · rintro i _ _ _ within ⟨current, rfl, rfl⟩
    refine ArenaMeasured.with_bound ?_ (prependRangeGuardCost.property w heapLimit 0 _)
    ram_source_locals RangeNative.Source.prependRange_loop1
    ram_source_arena_step
    all_goals first | exact ⟨current, rfl, rfl⟩ | omega | split <;> omega
  · rintro i _ currentHeap _ active ⟨current, rfl, rfl⟩
    have capacity : cursor + 3 * i + 3 ≤ heapLimit := by omega
    obtain ⟨_, cost⟩ := Ram.LanguageCompiler.List.Cons.ready_cost .nat head current currentHeap
      (depth := 0) positive headFits capacity
    refine ArenaMeasured.with_bound ?_ (prependRangeBodyCost.property w heapLimit 0 _)
    ram_source_locals RangeNative.Source.prependRange_loop1
    ram_source_arena_step
    all_goals try omega
    ram_source_arena_call exact using cost via
      RangeNative.Source.imports.RangeNative.Operations.consNat.embedding
    all_goals first | exact ⟨_, rfl, by omega⟩ | omega
  · rw [Equiv.apply_symm_apply]
    exact ⟨tail, rfl, rfl⟩

/-- Compose the generated bindings and return with the measured loop. The
function bound includes both initialization instructions. -/
theorem prependRange_measured {w heapLimit cursor : Nat}
    (count head : Nat) (tail : Option (NodeRef .nat)) (heap : Heap)
    (positive : 0 < w) (countFits : count < 2 ^ w) (headFits : head < 2 ^ w)
    (space : cursor + 3 * count ≤ heapLimit) :
    ArenaMeasured RangeNative.Source.program w heapLimit 1
      (RangeNative.Source.program.body RangeNative.Source.prependRangeId)
      (fun _ control finalCursor steps =>
        ∃ value, control = .returned value ∧ steps + 2 ≤ prependRangeBodyBound count ∧
          finalCursor = cursor + 3 * count)
      ⟨RangeNative.Source.prependRange_args count head tail, heap⟩ cursor := by
  have loop := prependRange_loop_measured count head tail heap positive countFits headFits space
  ram_source_arena_step
  refine loop.mono_post ?_
  rintro ⟨locals, finish⟩ _ _ steps ⟨⟨rfl, current, finalLocals, rfl⟩, bounded⟩
  change View locals = _ at finalLocals
  rw [← View.symm_apply_apply locals, finalLocals]
  ram_source_locals RangeNative.Source.prependRange_loop1
  ram_source_arena_step
  simp only [prependRangeBodyBound, prependRangeCost, Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, primCodeSize,
    show RangeNative.Source.signatures[RangeNative.Source.prependRangeId].result =
      Ty.option (.node .nat) from rfl, fieldCount]
  omega

/-- The preloaded invocation returns the specified list and keeps its original
tail available. The same halted run has the inferred instruction bound and
uses exactly three fresh arena words per iteration. -/
theorem prependRange_execute {w heapLimit cursor : Nat} {placement : Nat → Ram.Word w}
    (count head : Nat) (values : List Nat) (tail : Option (NodeRef .nat)) {heap : Heap}
    (observed : (Representation.list .nat).Rel values tail heap)
    {initial : Ram.Source.State w}
    (launch : FunctionArenaLaunch RangeNative.Source.program RangeNative.Source.prependRangeId
      1 heapLimit placement (RangeNative.Source.prependRange_args count head tail)
      heap cursor initial)
    (space : cursor + 3 * count ≤ heapLimit) :
    ∃ outcome : FunctionArenaExecution RangeNative.Source.program RangeNative.Source.prependRangeId
        1 heapLimit placement (RangeNative.Source.prependRange_args count head tail) heap initial,
      (Representation.list .nat).Rel (List.replicate count head ++ values)
        outcome.value outcome.heap ∧
      (Representation.list .nat).Rel values tail outcome.heap ∧
      outcome.cursor = cursor + 3 * count ∧ outcome.bodySteps ≤ prependRangeBodyBound count ∧
      outcome.result.steps ≤ Ram.LocalCompiler.Function.callSteps
        (programControl RangeNative.Source.program)
        (lowerFunc RangeNative.Source.program RangeNative.Source.prependRangeId)
        (prependRangeBodyBound count) + 1 := by
  have measured := prependRange_measured count head tail heap launch.positive
    (launch.arguments .here) (launch.arguments (.there .here)) space
  obtain ⟨outcome, allocated, result, shape, bodyBound, stepsBound⟩ :=
    measured.execute_le_of_bound (P := fun _ _ endCursor => endCursor = cursor + 3 * count)
      (RangeNative.prependRange_refines (count, head, values) trivial) launch
      ⟨rfl, rfl, observed⟩
  change (Representation.list .nat).Rel (RangeNative.prependRange count head values)
    outcome.value outcome.heap at result
  rw [prependRange_eq] at result
  exact ⟨outcome, result, Representation.list_mono observed shape, allocated, bodyBound, stepsBound⟩

end Complexity.Language.Examples.LinkedList.NativeRange
