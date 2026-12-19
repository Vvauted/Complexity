/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Language.Syntax

/-!
# From a measured block to a function invocation

[Ranked loops](ComplexityDocs/Verification/RankedLoop.html) ·
[Arena launches](ComplexityDocs/Verification/ArenaTotal.html)

A block may return directly or fall through to a final return. The
function in `Examples.Language.Trim` handles these two cases after
initializing its left and right endpoints. Use `ram_source_total_intro`
to introduce the source parameters in order. The remaining goal is
a total-correctness proof with no machine parameters.
-/

namespace ComplexityDocs.Verification.ArenaReturns

open Complexity.Language Ram.LanguageCompiler

source_program Pick where
  def first (x : Nat) (y : Nat) : Nat := do
    return x

example : FunctionTotal Pick.program Pick.firstId (fun _ _ => True)
    (fun args heap value finish => value = args.head ∧ finish = heap) := by
  ram_source_total_intro (x y)
  intro h _
  exact (TotalWP.ret_iff _).mpr ⟨rfl, rfl⟩

/-!
## Returning a fallback

`ArenaReturns` records a successful return, the exact final cursor and
a core step bound. It uses the existing `ArenaMeasured` execution.
The example reserves enough for the more expensive path. The fallback
word must fit only in a state in which control can reach it.
-/

variable {signatures : List Signature} {program : Program signatures}
  {Γ : List Ty} {before : Stmt signatures Γ .nat} {entry : State Γ}
  {normal : State Γ → Prop} {returned : Nat → State Γ → Prop}
  {w limit depth cursor last cost : Nat}

example (observed : ArenaMeasured program w limit depth before
    (fun s ctrl final steps =>
      (ctrl.Satisfies normal returned s ∧ final = last) ∧ steps ≤ cost) entry cursor)
    (fallback : Atom Γ .nat) (fits : ∀ s, normal s → fallback.eval s.locals < 2 ^ w) :
    ArenaReturns program w limit depth (.seq before (.ret fallback))
      entry cursor last (cost + 2 + 4) := by
  fail_if_success solve | clear fits; exact ArenaReturns.seq_ret observed (by intros; assumption)
  exact ArenaReturns.seq_ret observed fits

/-!
For preceding bindings, apply `ArenaReturns.letPrim` once per binding.
It uses the actual primitive and its emitted instruction count. Pass
the assembled result to `ArenaReturns.execute` with the source contract,
launch and input. This adds initialization, the outer invocation and halt.
The result retains the mathematical postcondition and final cursor. As
with other launches, loading the arguments is outside the invocation.
-/

end ComplexityDocs.Verification.ArenaReturns
