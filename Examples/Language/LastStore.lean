/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BudgetExecution
import Complexity.Language.Eval.ViewAutomation
import Complexity.Language.Heap.Automation
import Complexity.Language.Heap.UpdatedView
import Complexity.Language.Syntax
import Complexity.Language.Verification.Entry

/-!
# Reading through an overlapping view after two stores

Both writes target the first view. The read through the second view sees
the most recent store to its absolute location, even for coincident writes.
-/

namespace Complexity.Language.Examples.LastStore

open Ram.LanguageCompiler
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def probe (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (j : Nat) (k : Nat)
      (u : Nat) (v : Nat) : Nat := do
    xs.set i u
    xs.set j v
    let result ← ys.get k
    return result

/-- The second store takes precedence. All other cells outside the two writes survive. -/
def observed (a b : Array Nat) (xs ys : Buffer .nat) (i j k u v : Nat)
    (h : Heap) (out : Nat) (finish : Heap) : Prop :=
  ∃ (hi : i < a.size) (hj : j < (a.set i u).size) (hk : k < b.size),
    xs.Contents finish ((a.set i u).set j v) ∧
    out = (if (xs.object, xs.offset + j) = (ys.object, ys.offset + k) then v
      else if (xs.object, xs.offset + i) = (ys.object, ys.offset + k) then u else b[k]) ∧
    Heap.PreservesOutside ({(xs.object, xs.offset + i)} ∪ {(xs.object, xs.offset + j)}) h finish

/-- Only the initial views and three index bounds are required. -/
theorem probe_total (a b : Array Nat) :
    Ops.probe_contract (fun xs ys i j k _ _ h =>
      xs.Contents h a ∧ ys.Contents h b ∧ i < a.size ∧ j < a.size ∧ k < b.size)
      (observed a b) := by
  apply (Ops.probe_total_iff _ _).mpr
  rintro xs ys i j k u v h ⟨left, right, hi, hj, hk⟩
  apply eval_of_triple
  rw [Ops.probe_eq]
  mvcgen_views
  refine ⟨hi, by simpa only [Array.size_set] using hj, hk, by assumption, ?_, ?_⟩
  · simp only [Buffer.afterStore, Array.getElem_mapIdx]
  · heap_frame

/-- Compiler-derived budget for the stores, read and return. -/
def probeBudget := function_budget% Ops.program Ops.probeId

/-- One launched invocation supplies the result, frame and both step bounds. -/
theorem probe_by_budget {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs ys : Buffer .nat) (i j k u v : Nat) (a b : Array Nat) {h : Heap}
    (left : xs.Contents h a) (right : ys.Contents h b)
    (hi : i < a.size) (hj : j < a.size) (hk : k < b.size) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Ops.program Ops.probeId 0 limit placement
      (Ops.probe_args xs ys i j k u v) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Ops.program Ops.probeId 0 limit placement
        (Ops.probe_args xs ys i j k u v) h entry,
      observed a b xs ys i j k u v h outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ h.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ probeBudget.price.val ∧ outcome.result.steps ≤ probeBudget.steps :=
  probeBudget.execute_arena_covered launch (probe_total a b) ⟨left, right, hi, hj, hk⟩

end Complexity.Language.Examples.LastStore
