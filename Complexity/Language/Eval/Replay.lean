/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Simp
import Complexity.Language.Tactic.Observations
import Lean.Elab.Tactic

/-!
# Replay one source equation with local observations

`source_replay f_eq` opens the selected equation once. The remaining
source actions use successful access and call equations and local
comparisons. Use `using [facts]` for selected observations and
`simp [rules]` for explicit mathematical simplification rules.
No recursive equation is added to the simplification set by the tactic.
-/

namespace Complexity.Language.SourceReplay

open Lean Meta Elab Tactic

private def outcome (type : Lean.Expr) : Bool :=
  match type.consumeMData.eq? with
  | some (_, _, result) => result.isAppOf ``Part.some || result.isAppOf ``Except.ok
  | none => false

private def context (terms : Array (TSyntax `term)) : TacticM MkSimpContextResult := do
  let lemmas ← terms.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  let stx ← `(tactic| simp (config := { failIfUnchanged := false }) [source_eval, $lemmas,*])
  mkSimpContext stx false

/-- Normalize both sides of each observed effect with the same rules
as the goal. An open argument can otherwise simplify to a match before
the equation at its original spelling can be used. -/
private def normalize (terms : Array (TSyntax `term)) : TacticM Unit := withMainContext do
  let mut ids := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if outcome type && !type.hasExprMVar then ids := ids.push decl.fvarId
  if ids.isEmpty then return
  let rules ← context terms
  let (result, _) ← simpGoal (← getMainGoal) rules.ctx (simprocs := rules.simprocs)
    (simplifyTarget := false) (fvarIdsToSimp := ids)
  replaceMainGoal (result.toList.map Prod.snd)

/-- Do not insert arbitrary local functions or recursive hypotheses
with unsolved conditions as simplifier rules. An ordering can also
refute an earlier guard in the reverse direction. -/
private def observed : TacticM (Array (TSyntax `term)) := withMainContext do
  let mut facts := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.hasExprMVar then continue
    let h := decl.toExpr
    if type.isAppOfArity ``LT.lt 4 && type.getAppArgs[0]!.isConstOf ``Nat then
      facts := facts.push (← Term.exprToSyntax (← mkAppM ``Nat.not_lt_of_gt #[h]))
    else if type.isAppOfArity ``LE.le 4 && type.getAppArgs[0]!.isConstOf ``Nat then
      facts := facts.push (← Term.exprToSyntax (← mkAppM ``Nat.not_lt_of_ge #[h]))
    let scalar := match type.eq? with
      | some (ty, _, _) => ty.isConstOf ``Nat || ty.isConstOf ``Bool
      | _ => false
    if outcome type || scalar || type.isAppOf ``Ne || type.isAppOf ``Not ||
        type.isAppOf ``LT.lt || type.isAppOf ``LE.le then
      facts := facts.push (← Term.exprToSyntax h)
  return facts

private def replay (equation : TSyntax `term) (facts hints : Array (TSyntax `term)) :
    TacticM Unit := withoutRecover <| focusAndDone <| withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if !outcome target || target.hasExprMVar then
    throwError "expected an equation with a determined source result"
  for fact in facts do Observations.exposeFacts fact
  evalTactic (← `(tactic| rw [($equation)]))
  unless (← getUnsolvedGoals).isEmpty do normalize hints
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let rules ← context (hints ++ (← observed))
      let (result, _) ← simpGoal (← getMainGoal) rules.ctx (simprocs := rules.simprocs)
      replaceMainGoal (result.toList.map Prod.snd)
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      throwError "source replay stopped at{indentExpr (← getMainTarget)}"

/-- Open one source equation. Supply selected records or proofs with
`using`, and additional mathematical rewrite rules with `simp`. -/
syntax "source_replay " term:max (" using " "[" term,+ "]")?
  (" simp " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| source_replay $equation $[using [$facts,*]]? $[simp [$hints,*]]?) =>
    replay equation (facts.map (·.getElems) |>.getD #[]) (hints.map (·.getElems) |>.getD #[])

end Complexity.Language.SourceReplay
