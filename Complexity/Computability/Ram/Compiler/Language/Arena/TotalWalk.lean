/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.AccessTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ChoiceTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ScopeTotal

/-!
# Follow successful source effects in a measured proof

An existing totality certificate selects the actual access and its
continuation. The author supplies the relevant word bounds and the
resource comparison. The simpler `ram_source_arena_step` remains
available where a proof needs to stop before an effect.
-/

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

/-- Retain the source postcondition on the same measured return. The cost
is a core bound. No function initialization or external invocation is added. -/
theorem observe {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {Γ : List Ty} {result : Ty}
    {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {w limit depth cursor last bound : Nat}
    {normal : Complexity.Language.State Γ → Prop}
    {returned : Value result → Complexity.Language.State Γ → Prop}
    (total : TotalWP program stmt normal returned entry)
    (measured : ArenaReturns program w limit depth stmt entry cursor last bound) :
    ArenaMeasured program w limit depth stmt
      (fun finish control final steps => ∃ value, control = .returned value ∧
        final = last ∧ steps ≤ bound ∧ returned value finish) entry cursor := by
  apply ArenaMeasured.of_totalWP_post total
  apply measured.mono_post
  rintro _ _ _ _ ⟨value, rfl, rfl, le⟩ result
  exact ⟨value, rfl, rfl, le, result⟩

end Ram.LanguageCompiler.ArenaReturns

namespace Ram.LanguageCompiler.Arena.Tactic

open Lean Meta Elab Tactic
open Ram.LanguageCompiler.Tactic

/-- Carry a source theorem through supported decisions and heap operations.
Retain the specialized theorem under the chosen name at a stopping point. -/
syntax "ram_source_arena_walk" " using " term " as " ident : tactic

private def currentType : TacticM Lean.Expr := withMainContext do
  return (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData

private def rangeOrOutcome : TacticM Unit := withMainContext do
  -- The caller's open price can be exposed by apply. A local Nat
  -- with an unrelated role is not a proof of a resource obligation.
  unless ← isProp (← currentType) do return
  evalTactic (← `(tactic| first | assumption | ram_source_arena_step))

/-- Introduce equations from the checked rule. Stop at the source proof
of the child, before introducing anything in the child's own postcondition. -/
private partial def followTotal (name : TSyntax `ident) : TacticM Unit := withMainContext do
  let target ← currentType
  if target.isForall then
    if target.bindingDomain!.consumeMData.isAppOf ``Complexity.Language.TotalWP then
      let (fvar, goal) ← (← getMainGoal).intro1P
      replaceMainGoal [goal]
      withMainContext do
        let next ← Term.exprToSyntax (mkFVar fvar)
        let body ← currentType
        if body.isAppOf ``And then
          evalTactic (← `(tactic| apply And.intro))
        onGoals do
          if (← currentType).isAppOf ``Ram.LanguageCompiler.ArenaMeasured then
            evalTactic (← `(tactic| ram_source_arena_walk using $next as $name:ident))
          else
            rangeOrOutcome
    else
      evalTactic (← `(tactic| try assumption))
      unless (← getUnsolvedGoals).isEmpty do
        evalTactic (← `(tactic| intro))
        followTotal name
  else
    rangeOrOutcome

private def startsWithWrite (statement : Lean.Expr) : MetaM Bool := do
  let_expr Complexity.Language.Stmt.seq _ _ _ head _ := statement | return false
  return (← whnf head).isAppOf ``Complexity.Language.Stmt.write

elab_rules : tactic
  | `(tactic| ram_source_arena_walk using $evidence as $name:ident) => focus <| withMainContext do
    if (← currentType).isAppOf ``Ram.LanguageCompiler.ArenaReturns then
      evalTactic (← `(tactic| unfold Ram.LanguageCompiler.ArenaReturns))
    let_expr Ram.LanguageCompiler.ArenaMeasured _ p _ _ _ _ _ _ _ s _ := ← measuredTarget |
      throwError "expected ArenaMeasured, ArenaObservation or ArenaReturns"
    let statement ← exposeStatement 7
    let program ← Term.exprToSyntax p
    let fragment ← Term.exprToSyntax statement
    let entry ← Term.exprToSyntax s
    let total ← Term.exprToSyntax (← Term.elabTermAndSynthesize (← `(term|
      ($evidence : Complexity.Language.TotalWP $program $fragment _ _ $entry))) none)
    let primitive := statement.isAppOf ``Complexity.Language.Stmt.letPrim
    if primitive || statement.isAppOf ``Complexity.Language.Stmt.alloc then
      let child ← if primitive then do
        evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.letPrim))
        `(term| (Complexity.Language.TotalWP.letPrim_iff _ _).mp $total)
      else do
        evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.alloc))
        `(term| (Complexity.Language.TotalWP.alloc_iff _ _ _).mp $total)
      onGoals do
        if let .letE _ _ value body _ := ← currentType then
          liftMetaTactic1 fun goal => goal.replaceTargetDefEq (body.instantiate1 value)
        if (← currentType).isAppOf ``Ram.LanguageCompiler.ArenaMeasured then
          evalTactic (← `(tactic| ram_source_arena_walk using $child as $name:ident))
        else
          rangeOrOutcome
      return
    if statement.isAppOf ``Complexity.Language.Stmt.read then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.read_of_total $total))
    else if ← startsWithWrite statement then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.write_then_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.write then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.write_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.ite then
      evalTactic (← `(tactic| first
        | refine Ram.LanguageCompiler.ArenaMeasured.iteTrue_of_total $total
            (by first | rfl | assumption) ?_
        | refine Ram.LanguageCompiler.ArenaMeasured.iteFalse_of_total $total
            (by first | rfl | assumption) ?_
        | apply Ram.LanguageCompiler.ArenaMeasured.ite_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.matchOption then
      evalTactic (← `(tactic|
        apply Ram.LanguageCompiler.ArenaMeasured.matchOption_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.scope then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.scope_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.skip ||
        statement.isAppOf ``Complexity.Language.Stmt.ret then
      if statement.isAppOf ``Complexity.Language.Stmt.ret then
        evalTactic (← `(tactic| have $name := (Complexity.Language.TotalWP.ret_iff _).mp $total))
      else
        evalTactic (← `(tactic| have $name := Complexity.Language.TotalWP.skip_iff.mp $total))
      rangeOrOutcome
      return
    else
      evalTactic (← `(tactic| have $name := $total))
      return
    onGoals (followTotal name)

end Ram.LanguageCompiler.Arena.Tactic
