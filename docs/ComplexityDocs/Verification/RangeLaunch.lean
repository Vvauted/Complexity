/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Realization.Launch

/-!
# Reusing a successful source execution at launch

[Invocation contracts](ComplexityDocs/Verification/FunctionContract.html) ·
[Function costs](ComplexityDocs/Verification/FunctionPrice.html)

Import `Complexity.Computability.Ram.Compiler.Language.Realization.Launch`.
Use `launch.execute_le_of_rangePreserving total bodies nesting cost input`
when every body in the program preserves word ranges. The source proof supplies
a successful execution, including bounds checks. The launch supplies argument
and heap ranges. The result pairs the postcondition on the actual returned
value and heap with a step bound including the outer call and halt.

## Reading a cell

The source contract requires a contents observation and a valid index.
It has no word width, stack allowance or time budget.
-/

namespace ComplexityDocs.Verification.RangeLaunch

open Complexity.Language Ram.LanguageCompiler

source_program Lookup where
  def fetch (xs : Buffer Nat) (i : Nat) : Nat := do
    let value ← xs.get i
    return value

private theorem fetch_total (a : Array Nat) :
    Lookup.fetch_contract (fun xs i h => xs.Contents h a ∧ i < a.size)
      (fun _ i h value finish => ∃ hi : i < a.size, value = a[i] ∧ finish = h) := by
  apply (Lookup.fetch_total_iff _ _).mpr
  rintro xs i h ⟨observed, hi⟩
  refine ⟨a[i], h, ?_, hi, rfl, rfl⟩
  simpa only [Lookup.fetch_eq, bind_pure] using Buffer.readM_eq_ok (observed.read hi)

private theorem bodies (w : Nat) : ∀ f, RangePreserving w (Lookup.program.body f) := by
  intro f
  refine Fin.cases ?_ (fun i => Fin.elim0 i) f
  exact ⟨trivial, trivial, trivial⟩

private theorem nesting : FunctionDepthBound Lookup.program Lookup.fetchId
    (fun _ _ => True) (fun _ _ => 0) := by
  apply FunctionDepthBound.of_stmt
  intro args heap _
  apply StmtDepthBound.read_uniform
  intro value
  exact StmtDepthBound.ret _ _

private def price := function_cost% Lookup.program Lookup.fetchId

/-!
The read and return introduce no nested calls. The uniform depth and cost
certificates need no extra premises. A fitting index can still be out of bounds,
so the invocation needs `hi`. The loaded cell fits by the launch's represented heap.
-/

variable {w heapLimit : Nat} {placement : Nat → Ram.Word w}
variable {heap : Heap} {entry : Ram.Source.State w}

example {xs : Buffer .nat} {i : Nat} {a : Array Nat}
    (launch : FunctionLaunch Lookup.program Lookup.fetchId 0 heapLimit placement
      (Lookup.fetch_args xs i) heap entry)
    (observed : xs.Contents heap a) (hi : i < a.size) :
    ∃ run : FunctionExecution Lookup.program Lookup.fetchId heapLimit placement
        (Lookup.fetch_args xs i) heap entry,
      run.value = a[i] ∧ run.heap = heap ∧
      run.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl Lookup.program)
        (lowerFunc Lookup.program Lookup.fetchId) price.val + 1 := by
  obtain ⟨run, ⟨_, value, same⟩, paid⟩ := launch.execute_le_of_rangePreserving
    (fetch_total a) (bodies w) nesting price.property ⟨observed, hi⟩
  exact ⟨run, value, same, paid⟩

/-- At the first invalid index, no successful invocation can witness the claim. -/
example {xs : Buffer .nat} :
    ¬Nonempty (FunctionExecution Lookup.program Lookup.fetchId heapLimit placement
      (Lookup.fetch_args xs xs.length) heap entry) := by
  rintro ⟨run⟩
  obtain ⟨_, execution, _⟩ := Program.eval_eq_ok_iff.mp run.source
  cases execution with
  | read loaded _ =>
    obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp loaded
    exact Nat.lt_irrefl xs.length bound

/-!
## Input-dependent depth and cost

Suppose both resource proofs require a representation invariant `rep` from
the source input. Supply it once through `nested`. The default `priced` can
reuse either the source input or the depth premise. The `capacity` proof only
compares nesting at the current arguments and heap with the launch depth.
-/

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {args : Env signatures[fn].params} {depth : Nat}
    {valid rep : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {height cost : Env signatures[fn].params → Heap → Nat}
    (launch : FunctionLaunch program fn depth heapLimit placement args heap entry)
    (total : FunctionTotal program fn (fun xs h => valid xs h ∧ rep xs h) post)
    (ranges : ∀ f, RangePreserving w (program.body f))
    (stack : FunctionDepthBound program fn rep height)
    (input : valid args heap ∧ rep args heap)

include launch total ranges stack input

example (time : FunctionCostBound program fn rep cost) :
    height args heap ≤ depth →
    ∃ run : FunctionExecution program fn heapLimit placement args heap entry,
      post args heap run.value run.heap ∧
      run.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (cost args heap) + 1 := by
  fail_if_success
    have := launch.execute_le_of_rangePreserving total ranges stack time input
      (nested := And.right)
  intro enough
  fail_if_success
    have := launch.execute_le_of_rangePreserving total ranges stack time input
      (capacity := fun _ _ => enough)
  exact launch.execute_le_of_rangePreserving total ranges stack time input
    (nested := And.right) (capacity := fun _ _ => enough)

/-!
For a different cost condition, `priced` receives both the source and depth
premises. Here the cost certificate also needs an extra input restriction.
-/

example {small : Env signatures[fn].params → Heap → Prop}
    (time : FunctionCostBound program fn (fun xs h => rep xs h ∧ small xs h) cost)
    (enough : height args heap ≤ depth) :
    small args heap →
    ∃ run : FunctionExecution program fn heapLimit placement args heap entry,
      post args heap run.value run.heap ∧
      run.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (cost args heap) + 1 := by
  fail_if_success
    have := launch.execute_le_of_rangePreserving total ranges stack time input
      (nested := And.right) (capacity := fun _ _ => enough)
  intro restricted
  exact launch.execute_le_of_rangePreserving total ranges stack time input
    (nested := And.right) (priced := fun _ hd => ⟨hd, restricted⟩)
    (capacity := fun _ _ => enough)

/-!
`execute_le_of_rangePreserving` requests evidence for the entire table.
For a fixed budget with unrelated bodies, use the
[entry-specific check](ComplexityDocs/Verification/CallCoverage.html).
Calls that require additional arithmetic bounds, slicing, allocation or loops
can use `launch.execute_le` with a separate realization proof.
-/

end ComplexityDocs.Verification.RangeLaunch
