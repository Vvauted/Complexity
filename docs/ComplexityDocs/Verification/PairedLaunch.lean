/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution.Space
import Examples.Language.MixedTable

/-!
# Launching a function with a conditional work and depth bound

[Range-preserving launches](ComplexityDocs/Verification/RangeLaunch.html) ·
[Uniform budgets](ComplexityDocs/Verification/FunctionBudget.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic`
for `ram_execute`. At a preloaded launch, supply a paired work and depth
proof and a source contract. They may need different facts at the same entry.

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
Here `seen` supplies the contents. The flag in the launch arguments
rules out the read and meets the resource precondition. The `as` clause
names the execution, source postcondition, instruction bound and `Within`
proof in that order.

The default cover checks the query and its reachable helpers. The unrelated
successor prevents a whole-table range proof, as `not_all_ranges` shows.
The driver checks that zero internal levels fit the original allowance.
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
  ram_execute launch using disabled, (query_total a) as out post paid within
  exact ⟨out, post, paid, within, within.heapAccesses_card_le⟩

/-!
`callSteps` includes the outer invocation and the final `+ 1` pays for the
halt. The address bound counts distinct words touched during the run,
including stack accesses. It gives an upper bound at the launch allowance.
Input loading and external scheduling are outside the invocation.

## Checking the limits

`queryBudget.property` gives the paired bound for both branches. The
uniform budget needs two internal levels. The helper's own budget fits
one level but belongs to another function. The disabled proof fits the
one-level launch. Use `via cover` to supply the reachable fragment
explicitly.
-/

example : ¬ queryBudget.nesting.val ≤ 1 := by decide

example (seen : xs.Contents initial a)
    (launch : FunctionLaunch Ops.program Ops.queryId 1 heapLimit placement
      (Ops.query_args xs i cap false) initial entry) :
    ∃ out : FunctionExecution Ops.program Ops.queryId heapLimit placement
        (Ops.query_args xs i cap false) initial entry, out.Within 1 := by
  have cover : RangeClosedAt w Ops.program Ops.queryId := by ram_source_ranges_at
  fail_if_success
    ram_execute launch using queryBudget, (query_total a) via cover as out post paid within
  fail_if_success
    ram_execute launch using cappedBudget.property, (query_total a) via cover as out post paid within
  ram_execute launch using disabled, (query_total a) via cover as out post paid within
  exact ⟨out, within⟩

-- The enabled launch needs its own price and an in-bounds index.
example (seen : xs.Contents initial a) (hi : i < a.size)
    (launch : FunctionLaunch Ops.program Ops.queryId 2 heapLimit placement
      (Ops.query_args xs i cap true) initial entry) :
    ∃ out : FunctionExecution Ops.program Ops.queryId heapLimit placement
        (Ops.query_args xs i cap true) initial entry,
      out.value = min (a.getD i cap) cap ∧ out.result.steps ≤ queryBudget.steps ∧ out.Within 2 := by
  fail_if_success
    ram_execute launch using disabled, (query_total a) as out post paid within
  fail_if_success
    clear hi
    ram_execute launch using queryBudget.property, (query_total a) as out post paid within
  ram_execute launch using queryBudget.property, (query_total a)

/-! ## Supplying one proof

Pair the source contract first and the work and depth proof second.
The helper's contract cannot replace the query's, even though both
return the same minimum on this path. The pair still needs the index bound.
-/

example (seen : xs.Contents initial a) (hi : i < a.size)
    (launch : FunctionLaunch Ops.program Ops.queryId 2 heapLimit placement
      (Ops.query_args xs i cap true) initial entry) :
    ∃ out : FunctionExecution Ops.program Ops.queryId heapLimit placement
        (Ops.query_args xs i cap true) initial entry,
      out.value = min (a.getD i cap) cap ∧ out.result.steps ≤ queryBudget.steps ∧ out.Within 2 := by
  have cover : RangeClosedAt w Ops.program Ops.queryId := by ram_source_ranges_at
  fail_if_success
    ram_execute launch using (query_total a) via cover as out post paid within
  fail_if_success
    ram_execute launch using (And.intro (capped_total a) queryBudget.property) via cover
      as out post paid within
  fail_if_success
    clear hi
    ram_execute launch using (And.intro (query_total a) queryBudget.property) via cover
      as out post paid within
  ram_execute launch using (And.intro (query_total a) queryBudget.property) via cover
    as out post paid within
  exact ⟨out, post, paid, within⟩

end ComplexityDocs.Verification.PairedLaunch
