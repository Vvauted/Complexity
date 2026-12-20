/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.Guard
import Complexity.Language.Tactic.Observations
import Complexity.Language.Tactic.ReadEvidence
import Complexity.Language.Verification.PathRules
import Lean.Meta.Tactic.Apply

/-!
# Execute the known prefix of a source WP proof

`source_path using [read, write]` follows the reached statements of a
`TotalWP` goal. It stops at the mathematical postcondition, a decision
without evidence, or an operation for which it lacks a rule or an
observation. No callee body or loop is unfolded. A normal continuation
sees the actual updated state. A return bypasses the remaining sequence.

The hint list is optional. A successful access in the context can be
used regardless of its position. The entire typed operation, including
the input heap and a store's payload, must match. Stopping leaves the
last proved prefix in place and no guessed witness in the remaining goal.

With `+reads`, try explicitly selected indexed read rules and then
current buffer contents if an equation is missing. Infer each index
from the reached statement. A rule must establish its preconditions,
including the bound for that index.
-/

namespace Complexity.Language.SourcePath

open Lean Meta Elab Tactic

initialize registerTraceClass `Complexity.sourcePath

/-- An access rule first introduces its own unknown result. Only match
the determined inputs, then allow this result to be assigned by the
successful equation at the reached heap. -/
private def access (g : MVarId) (rule : Name) (ctx : MkSimpContextResult)
    (indexed : Option (Array Lean.Expr)) : MetaM MVarId := do
  let [witness, effect, next] ← g.apply (mkConst rule) { newGoals := .all } | failure
  let type ← instantiateMVars (← effect.getType)
  let some (_, lhs, rhs) := type.eq? | failure
  let lhs := lhs.consumeMData
  let_expr Except.ok _ _ value := rhs | failure
  unless value == mkMVar witness && !lhs.hasMVar do failure
  for decl in ← getLCtx do
    let seen := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    let some (_, op, ok) := seen.eq? | continue
    if seen.hasMVar || !ok.isAppOf ``Except.ok then continue
    unless ← SourceGuard.sameAccess lhs op.consumeMData do continue
    unless (← isDefEq type seen) && (← witness.isAssigned) do failure
    effect.assign decl.toExpr
    return next
  if let some rules := indexed then
    let (simple, _) ← Meta.simp lhs ctx.ctx ctx.simprocs
    let read ← SourceGuard.readAddress simple.expr
    unless ← SourceGuard.sameRead lhs read do failure
    if let some h ← ReadEvidence.lookup? read rules (arith := true) then
      unless (← isDefEq type (← inferType h)) && (← witness.isAssigned) do failure
      effect.assign h
      return next
  throwError "missing successful observation for {lhs}"

private def advance (ctx : MkSimpContextResult) (indexed : Option (Array Lean.Expr))
    (g : MVarId) (stmt entry : Lean.Expr) : MetaM MVarId := do
  if stmt.isAppOf ``Stmt.read then return ← access g ``TotalWP.read ctx indexed
  if stmt.isAppOf ``Stmt.write then return ← access g ``TotalWP.write ctx none
  if stmt.isAppOfArity ``Stmt.ite 6 then
    let atom := stmt.getAppArgs[3]!
    let (yes, h) ← SourceGuard.select ctx g atom entry
    let name := if yes then ``TotalWP.ite_true else ``TotalWP.ite_false
    let [test, rest] ← g.apply (mkConst name) | failure
    unless ← isDefEq (← test.getType) (← inferType h) do failure
    test.assign h
    return rest
  let name ← match stmt.getAppFn.constName? with
    | some ``Stmt.skip => pure ``TotalWP.skip
    | some ``Stmt.ret => pure ``TotalWP.ret
    | some ``Stmt.assign => pure ``TotalWP.assign
    | some ``Stmt.letPrim => pure ``TotalWP.letPrim
    | some ``Stmt.seq => pure ``TotalWP.seq_step
    | _ => failure
  let [next] ← g.apply (mkConst name) | failure
  return next

private def follow (hints : Array (TSyntax `term)) (reads := false) : TacticM Unit :=
    withoutRecover <| focus do
  let tag ← (← getMainGoal).getTag
  let mut selected := #[]
  for hint in hints do
    let facts ← Observations.selectFacts hint
    for h in facts do
      let t ← withMainContext do instantiateMVars (← inferType h)
      if reads && t.isForall then
        selected := selected.push h
      else
        let (_, g) ← (← getMainGoal).note (← mkFreshUserName `observation) h (some t)
        replaceMainGoal [g]
  let indexed := if reads then some selected else none
  let ctx ← withMainContext SourceGuard.rules
  let mut started := false
  repeat
    let g ← getMainGoal
    let type := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
    let_expr TotalWP _ _ _ _ body _ _ entry := type | break
    if body.hasMVar || entry.hasMVar then
      if !started then throwError "source_path needs a determined statement and entry state"
      break
    let stmt ← g.withContext (whnf body)
    let didStep ← Tactic.tryCatchRestore (do
      let next ← g.withContext (advance ctx indexed g stmt entry)
      replaceMainGoal [next]
      return true) fun err => do
        trace[Complexity.sourcePath] "stopped at {stmt.getAppFn}: {err.toMessageData}"
        pure false
    if !didStep then
      if !started then
        let operation := stmt.getAppFn.constName?.getD `statement
        throwError "source_path stopped at {operation}. Supply the reached test or access, or apply a source rule."
      break
    started := true
    if stmt.isAppOf ``Stmt.ret then break
  unless started do throwError "source_path expects a TotalWP goal"
  -- The caller continues in the original case, even after many nested WP rules.
  (← getMainGoal).setTag tag

/-- Follow source statements using known observations, leaving the
algorithm's own normal or return postcondition to the caller. -/
syntax "source_path" (" using " "[" term,+ "]")? : tactic

/-- Also use the current contents and selected indexed read rules. -/
syntax "source_path" " +reads" (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| source_path +reads $[using [$hints,*]]?) =>
    follow (hints.map (·.getElems) |>.getD #[]) true
  | `(tactic| source_path $[using [$hints,*]]?) =>
    follow (hints.map (·.getElems) |>.getD #[])

end Complexity.Language.SourcePath
