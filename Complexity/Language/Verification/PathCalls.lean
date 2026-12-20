/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Linking.Verification
import Complexity.Language.Tactic.Effects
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

private def coordinates (ctx : MkSimpContextResult) (p : Lean.Expr) : MetaM Lean.Expr :=
  if p.isAppOf ``TotalWP then pure p else prepareFact ctx p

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
