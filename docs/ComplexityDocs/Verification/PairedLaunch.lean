/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution.Space
import Examples.Language.MixedTable

/-!
# Launching a function with a conditional work and depth bound

[Range-preserving launches](ComplexityDocs/Verification/RangeLaunch.html) ·
[Uniform budgets](ComplexityDocs/Verification/FunctionBudget.html)

Import `Complexity.Computability.Ram.Compiler.Language.FunctionBudget` for
`FunctionWorkDepth.execute_covered_within`. Use it when the source contract
and the resource bound need different facts about the same input.

In `MixedTable`, an enabled query reads a cell and calls a selector through
a helper. A disabled query returns the cap immediately. The original source
contract `query_total a` requires the buffer contents in either case and a
valid index only when enabled. The following resource proof needs just the
disabled flag. It bounds successful realizations and supplies no termination
or memory evidence.
-/

namespace ComplexityDocs.Verification.PairedLaunch

open Complexity.Language Complexity.Language.Examples.MixedTable Ram.LanguageCompiler

/-- The disabled path pays for the return, branch and initialization.
It makes no internal calls. -/
theorem disabled :
    FunctionWorkDepth Ops.program Ops.queryId
      (Ops.query_onArgs fun _ _ _ enabled _ => enabled = false)
      (fun _ _ => 4 + 2 + 2) (fun _ _ => 0) := by
  ram_source_bounds_intro (xs i cap enabled)
  intro heap off
  change enabled = false at off
  subst enabled
  ram_source_bounds

/-! ## One halted invocation

The launch supplies the preloaded memory, argument ranges and capacity.
Pass the source input and the resource input separately. Here `rfl` checks
the flag in the actual arguments. A matching local resource hypothesis or
a resource domain of `True` lets you omit that proof.

The default cover checks the query and its reachable helpers. The unrelated
successor prevents a whole-table range proof, as `not_all_ranges` shows.
The capacity proof compares zero internal levels to the original allowance.
The outer frame still occupies space.
-/

variable {w depth heapLimit : Nat} {placement : Nat → Ram.Word w}
  {initial : Heap} {entry : Ram.Source.State w} {xs : Buffer .nat} {a : Array Nat} {i cap : Nat}

/-- The returned cap, full instruction charge and physical address bound
all concern the same run at the supplied allowance. -/
theorem disabledRun (seen : xs.Contents initial a)
    (launch : FunctionLaunch Ops.program Ops.queryId depth heapLimit placement
      (Ops.query_args xs i cap false) initial entry) :
    ∃ out : FunctionExecution Ops.program Ops.queryId heapLimit placement
        (Ops.query_args xs i cap false) initial entry,
      out.value = cap ∧
      out.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl Ops.program)
        (lowerFunc Ops.program Ops.queryId) (4 + 2 + 2) + 1 ∧
      out.Within depth ∧ out.heapAccesses.card ≤
        heapLimit + (depth + 1) * Ram.ABI.frameSize (programControl Ops.program) := by
  obtain ⟨out, post, paid, within⟩ :=
    disabled.execute_covered_within launch (query_total a) ⟨seen, by simp⟩ rfl
      (capacity := Nat.zero_le depth)
  exact ⟨out, post, paid, within, within.heapAccesses_card_le⟩

/-!
`callSteps` includes the outer invocation and the final `+ 1` pays for the
halt. The address bound counts distinct words touched during the run,
including stack accesses. It gives an upper bound at the launch allowance.
Input loading and external scheduling are outside the invocation.

## Checking the limits

The uniform query budget covers the enabled path too. Its two internal
levels exceed an allowance of one. The helper's own budget fits one level
but belongs to another function. The conditional proof applies at this
same launch without changing its capacity.
-/

example : ¬ queryBudget.nesting.val ≤ 1 := by decide

example (seen : xs.Contents initial a)
    (launch : FunctionLaunch Ops.program Ops.queryId 1 heapLimit placement
      (Ops.query_args xs i cap false) initial entry) :
    ∃ out : FunctionExecution Ops.program Ops.queryId heapLimit placement
        (Ops.query_args xs i cap false) initial entry, out.Within 1 := by
  have input : xs.Contents initial a ∧ (false = true → i < a.size) := ⟨seen, by simp⟩
  have cover : RangeClosedAt w Ops.program Ops.queryId := by ram_source_ranges_at
  fail_if_success
    have bad := queryBudget.property.execute_covered_within launch (query_total a) input
      (cover := cover)
  fail_if_success
    have bad := cappedBudget.property.execute_covered_within launch (query_total a) input
      trivial cover (Nat.le_refl 1)
  obtain ⟨out, _, _, within⟩ :=
    disabled.execute_covered_within launch (query_total a) input rfl cover (Nat.zero_le 1)
  exact ⟨out, within⟩

-- A legal enabled read still cannot use the disabled path's price.
example (seen : xs.Contents initial a) (hi : i < a.size)
    (launch : FunctionLaunch Ops.program Ops.queryId 2 heapLimit placement
      (Ops.query_args xs i cap true) initial entry) :
    ∃ out : FunctionExecution Ops.program Ops.queryId heapLimit placement
        (Ops.query_args xs i cap true) initial entry,
      out.value = min (a.getD i cap) cap ∧ out.result.steps ≤ queryBudget.steps ∧ out.Within 2 := by
  have input : xs.Contents initial a ∧ (true = true → i < a.size) := ⟨seen, fun _ => hi⟩
  fail_if_success
    have bad := disabled.execute_covered_within launch (query_total a) input
      (capacity := Nat.zero_le 2)
  exact queryBudget.execute_covered_within launch (query_total a) input

end ComplexityDocs.Verification.PairedLaunch
