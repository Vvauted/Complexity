/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.Asymptotics.Growth
import Complexity.Computability.Ram.Compiler.Language.Program.Time
import Complexity.Computability.Ram.Compiler.Language.Tactic

/-!
# Asymptotics of compiler-derived program bounds

`program_time_asymptotics [leaf, ...]` extends `growth_bound` with the
compiler's actual call and invocation overheads. It combines local and supplied
mathlib `IsBigO` proofs. Constants need a proof of `1 =O[l] growth`, which
the arithmetic pass can derive for standard polynomial targets at infinity.

Expose a chosen inferred budget with ordinary `unfold` first. The pass keeps
operation budgets and fixed compiler metadata opaque, and does not unfold
program bodies, assign instruction prices or infer loop recurrences. Missing
asymptotic leaves remain goals. Execution, capacity and termination proofs are
separate from this arithmetic composition.
-/

namespace Ram.LanguageCompiler

open Asymptotics

/-- Actual internal-call overhead preserves any asymptotic class that absorbs
constants. The callee's supplied body bound is not unfolded. -/
theorem isBigO_callCost {signatures : List Complexity.Language.Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length)
    {l : Filter Nat} {bound : Nat → Nat} {growth : Nat → ℝ}
    (bounded : IsBigO l (fun n => (bound n : ℝ)) growth)
    (one : IsBigO l (fun _ => (1 : ℝ)) growth) :
    IsBigO l (fun n => (callCost program fn (bound n) : ℝ)) growth := by
  have overhead : IsBigO l (fun _ => (callCost program fn 0 : ℝ)) growth := by
    simpa only [mul_one] using one.const_mul_left (callCost program fn 0 : ℝ)
  have equation : (fun n => (callCost program fn (bound n) : ℝ)) =
      (fun n => (bound n : ℝ) + (callCost program fn 0 : ℝ)) := by
    funext n
    rw [callCost_eq_add, Nat.cast_add]
  rw [equation]
  exact bounded.add overhead

end Ram.LanguageCompiler

namespace Complexity.Program

open Asymptotics

/-- Full-invocation overhead preserves any asymptotic class that absorbs
constants, without unfolding the program or its generated calling convention. -/
theorem isBigO_invocationBound {α β : Type*} [Input α] [Output β]
    (program : Complexity.Program α β)
    {l : Filter Nat} {bound : Nat → Nat} {growth : Nat → ℝ}
    (bounded : IsBigO l (fun n => (bound n : ℝ)) growth)
    (one : IsBigO l (fun _ => (1 : ℝ)) growth) :
    IsBigO l (fun n => (program.invocationBound (bound n) : ℝ)) growth := by
  have overhead : IsBigO l (fun _ => (program.invocationBound 0 : ℝ)) growth := by
    simpa only [mul_one] using one.const_mul_left (program.invocationBound 0 : ℝ)
  have equation : (fun n => (program.invocationBound (bound n) : ℝ)) =
      (fun n => (bound n : ℝ) + (program.invocationBound 0 : ℝ)) := by
    funext n
    rw [invocationBound_eq, Nat.cast_add]
  rw [equation]
  exact bounded.add overhead

namespace AsymptoticsTactic

open Lean

private def overheadRule : Name → Option Name
  | ``Ram.LanguageCompiler.callCost => some ``Ram.LanguageCompiler.isBigO_callCost
  | ``Complexity.Program.invocationBound => some ``Complexity.Program.isBigO_invocationBound
  | _ => none

/-- Combine Big-O bounds through compiler overheads and ordinary arithmetic.
Local bounds are available automatically. Unsupported comparisons stay goals.
No source body, operation budget or fixed compiler price is unfolded. -/
syntax "program_time_asymptotics" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| program_time_asymptotics [$certificates:term,*]) =>
      Asymptotics.Growth.evalGrowthBound certificates.getElems overheadRule

end AsymptoticsTactic
end Complexity.Program
