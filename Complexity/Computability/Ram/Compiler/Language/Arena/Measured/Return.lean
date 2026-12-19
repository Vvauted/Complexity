/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionExecution
import Complexity.Computability.Ram.Compiler.Language.Tactic

/-!
# Returning through a measured source block

A function often binds a few locals, runs a block that can return early
and supplies a result on fallthrough. These rules infer the surrounding
charges from the lowering and retain the final cursor. The source
specification supplies the mathematical result of the same invocation.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A measured return with an exact cursor. The bound is on core steps,
before function initialization, external invocation and halt. -/
abbrev ArenaReturns {signatures : List Signature} (program : Complexity.Language.Program signatures)
    (w limit depth : Nat) {Γ : List Ty} {result : Ty}
    (stmt : Complexity.Language.Stmt signatures Γ result)
    (entry : Complexity.Language.State Γ) (cursor last bound : Nat) : Prop :=
  ArenaMeasured program w limit depth stmt
    (fun _ ctrl final steps => ∃ value, ctrl = .returned value ∧ final = last ∧ steps ≤ bound)
    entry cursor

open Lean Elab Tactic in
/-- Open a totality proof with ordinary curried arguments. The heap and
source precondition remain to be introduced. -/
elab "ram_source_total_intro" " (" names:ident* ")" : tactic => focus do
  evalTactic (← `(tactic| apply Complexity.Language.FunctionTotal.of_wp))
  Ram.LanguageCompiler.Tactic.introduceArguments names.toList

namespace ArenaReturns

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {Γ : List Ty} {result : Ty} {entry : Complexity.Language.State Γ}
  {w limit depth cursor last bound : Nat}

/-- Bind an actual local and add the compiler's charge for its primitive. -/
theorem letPrim {τ : Ty} {value : Prim Γ τ}
    {next : Complexity.Language.Stmt signatures (τ :: Γ) result}
    (fits : PrimFits w entry.locals value)
    (rest : ArenaReturns program w limit depth next
      (Complexity.Language.State.cons (value.eval entry.locals) entry) cursor last bound) :
    ArenaReturns program w limit depth (.letPrim value next) entry cursor last
      (primCodeSize value + bound) := by
  refine ArenaMeasured.letPrim fits (rest.mono_post ?_)
  rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add_left le _⟩

/-- The suffix is evaluated only on fallthrough. Its charge bounds both
the normal path and the shorter direct return path. -/
theorem seq_ret {first : Complexity.Language.Stmt signatures Γ result} {value : Atom Γ result}
    {normal : Complexity.Language.State Γ → Prop}
    {returned : Value result → Complexity.Language.State Γ → Prop}
    (prefixRun : ArenaMeasured program w limit depth first
      (fun s ctrl final steps =>
        (ctrl.Satisfies normal returned s ∧ final = last) ∧ steps ≤ bound) entry cursor)
    (fits : ∀ s, normal s → ValueFits w (value.eval s.locals)) :
    ArenaReturns program w limit depth (.seq first (.ret value)) entry cursor last
      (bound + 2 + (2 * fieldCount result + 2)) := by
  apply ArenaMeasured.seq
  refine prefixRun.mono_post ?_
  rintro s ctrl _ steps ⟨⟨done, rfl⟩, le⟩
  cases ctrl with
  | normal =>
    exact ArenaMeasured.ret (fits s done) ⟨_, rfl, rfl, by omega⟩
  | returned v => exact ⟨v, rfl, rfl, by omega⟩
  | fault _ => exact False.elim done

/-- Publish a measured function's actual cursor and invocation cost
together with an independently proved source postcondition. -/
theorem execute {fn : Fin signatures.length}
    {args : Env signatures[fn].params} {heap : Heap}
    {placement : Nat → Word w} {initial : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (body : ArenaReturns program w limit depth (program.body fn) ⟨args, heap⟩ cursor last bound)
    (specification : FunctionTotal program fn pre post)
    (launch : FunctionArenaLaunch program fn depth limit placement args heap cursor initial)
    (input : pre args heap) :
    ∃ outcome : FunctionArenaExecution program fn depth limit placement args heap initial,
      post args heap outcome.value outcome.heap ∧ outcome.cursor = last ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound + 2) + 1 := by
  obtain ⟨outcome, cursorEq, result, _, _, steps⟩ :=
    ArenaMeasured.execute_le_of_bound (P := fun _ _ c => c = last) (bound := bound + 2)
      (body.mono_post (by
        rintro _ _ _ _ ⟨v, rfl, same, paid⟩
        exact ⟨v, rfl, Nat.add_le_add_right paid 2, same⟩))
      specification launch input
  exact ⟨outcome, result, cursorEq, steps⟩

end ArenaReturns

end Ram.LanguageCompiler
