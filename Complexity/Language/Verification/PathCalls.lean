/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Linking.Verification
import Complexity.Language.Tactic.Guard
import Complexity.Language.Tactic.Input
import Lean.Elab.Tactic.ElabTerm

/-!
# Using a helper inside a source correctness path

The function's total contract must match this call. Expose only the
declared input and the continuation at the returned value and heap.
An unsolved input remains a separate goal at its original state.
-/

namespace Complexity.Language.SourcePath

open Lean Meta Elab Tactic

/-- Use the public argument projections when a call refers back to the
caller's environment. This makes a postcondition and a separation
hypothesis use the same view names in subsequent frame search. -/
def projectArguments (p : Lean.Expr) : MetaM Lean.Expr := do
  Meta.transform p (post := fun e => do
    unless e.isAppOfArity ``Env.get 4 && !e.hasLooseBVars do return .done e
    let mut env := e.appFn!.appArg!
    unless env.isFVar || env.isAppOf ``Env.tail do return .done e
    let mut v := e.appArg!.consumeMData
    while v.isAppOf ``Var.there do
      env ← mkAppM ``Env.tail #[env]
      v := v.appArg!.consumeMData
    if v.isAppOf ``Var.here then return .done (← mkAppM ``Env.head #[env])
    return .done e)

/-- Recover the head of a generated argument predicate before exposing
its source projections. Keep contents and frames in their public form.
Only changes justified by conversion can be used as coordinates. -/
private def coordinates (ctx : MkSimpContextResult) (p : Lean.Expr) : MetaM Lean.Expr := do
  if p.hasMVar || p.isAppOf ``TotalWP then return p
  withNewMCtxDepth do
    let known := fun (e : Lean.Expr) =>
      e.isAppOf ``And || e.isAppOf ``Eq || e.isAppOf ``Buffer.Contents ||
      e.isAppOf ``Buffer.PreservesOutside || e.isAppOf ``Buffer.Disjoint
    let head ← whnfHeadPred p fun e => return !(known e)
    let t := if known head then head else p
    let (simple, _) ← Meta.simp t ctx.ctx ctx.simprocs
    let named := (← observing? (projectArguments simple.expr)).getD simple.expr
    if ← isDefEq p named then return named
    -- For example, a postcondition can also contain a reflexive equation.
    -- Propositional simplification of it must not block heap projections.
    let (reduced, _) ← Meta.dsimp t ctx.ctx ctx.simprocs
    let direct := (← observing? (projectArguments reduced)).getD reduced
    return if ← isDefEq p direct then direct else t

/-- A generated domain predicate can hide the entire input. Project
only a predicate applied to this entry's argument environment and heap.
Keep the original hypothesis and any unrelated predicates intact. -/
def exposeInputs (ctx : MkSimpContextResult) : TacticM Unit :=
    liftMetaTactic fun g => g.withContext do
      let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
      let_expr TotalWP _ _ _ _ _ _ _ entry := t | return [g]
      if entry.hasMVar then return [g]
      let locals ← mkAppM ``State.locals #[entry]
      let heap ← mkAppM ``State.heap #[entry]
      let mut goal := g
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let p := (← instantiateMVars decl.type).consumeMData
        if p.hasMVar || p.getAppNumArgs < 2 || p.isAppOf ``Eq then continue
        let args := p.appFn!.appArg!
        unless (← inferType args).isAppOf ``Env do continue
        unless ← withNewMCtxDepth (isDefEq args locals <&&> isDefEq p.appArg! heap) do
          continue
        unless ← isProp p do continue
        let type ← coordinates ctx p
        if type == p then continue
        for (proof, fact) in ← Observations.conjuncts decl.toExpr type do
          let (_, next) ← goal.note (← mkFreshUserName `input) proof (some fact)
          goal := next
      return [goal]

/-- Keep the user's facts intact. Only change the target at this entry. -/
def exposeGoal (ctx : MkSimpContextResult) : TacticM Unit :=
    liftMetaTactic fun g => g.withContext do
      let t ← coordinates ctx (← instantiateMVars (← g.getType))
      return [← g.replaceTargetDefEq t]

/-- Apply the contract at the selected call, retaining any input obligation
outside the continuation. Recover signature transport before unfolding
the call, so that a genuinely dependent signature can still be used. -/
def takeCall (ctx : MkSimpContextResult) (stmt : Lean.Expr) (spec : TSyntax `term) :
    TacticM (Option MVarId) := withMainContext do
  if let some linked ← whnfUntil stmt ``Stmt.callOfEq then
    let same ← Term.exprToSyntax linked.appFn!.appFn!.appArg!
    evalTactic (← `(tactic| apply TotalWP.callOfEq $same $spec))
  else
    evalTactic (← `(tactic| apply TotalWP.call $spec))
  let [input, body] ← getUnsolvedGoals
    | throwErrorAt spec "expected a total contract with all data arguments determined"
  let premise ← instantiateMVars (← input.getType)
  let post ← instantiateMVars (← body.getType)
  if premise.hasExprMVar || post.hasExprMVar then
    throwErrorAt spec "the function input or continuation still has unspecified arguments"
  let next ← SourceContract.enter body (prepare := coordinates ctx)
  setGoals [input]
  exposeGoal ctx
  let pending ← getMainGoal
  let proved ← tryTactic (SourceInput.closeWith "source call input" (pure ()) none)
  setGoals [next]
  return if proved then none else some pending

end Complexity.Language.SourcePath
