/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation
import Complexity.Language.Tactic.Contract
import Lean.Elab.Tactic.Omega
import Lean.Meta.Transform

/-!
# Discharging a reached function's input

Project available conjunctions and argument coordinates. Only close an
input if every premise follows at this entry state. A caller can extend
the leaf solver or reserve structural goals for a different tactic.
-/

namespace Complexity.Language.SourceInput

open Lean Meta Elab Tactic

/-- Make the available conjunctions accessible without changing the originals. -/
def unpack : TacticM Unit := liftMetaTactic fun initial => initial.withContext do
  let mut goal := initial
  let mut seen : Std.HashSet Lean.Expr := {}
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      seen := seen.insert (← instantiateMVars decl.type).consumeMData
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if type.hasExprMVar || !(← isProp type) then continue
    unless (← withReducible (whnf type)).isAppOf ``And do continue
    for (fact, proposition) in ← Observations.conjuncts decl.toExpr type do
      if seen.contains proposition.consumeMData then continue
      seen := seen.insert proposition.consumeMData
      let (_, g) ← goal.note (← mkFreshUserName `input) fact (some proposition)
      goal := g
  return [goal]

/-- Expose generated argument tuples but stop at the original input.
Reducing the value itself can hide ordinary arithmetic behind the
implementation of addition, subtraction or another source operation. -/
private def arguments : TacticM Unit := liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let target ← Meta.transform target (post := fun e => do
    let head := e.isAppOfArity ``Complexity.Language.Env.head 3
    if head || e.isAppOfArity ``Complexity.Language.Env.tail 3 then
      let args ← withReducible (whnf e.getAppArgs[2]!)
      if args.isAppOfArity ``Complexity.Language.Env.cons 4 then
        return .done args.getAppArgs[if head then 2 else 3]!
    return .done e)
  return [← goal.replaceTargetDefEq target]

private partial def discharge (guard? : Option (TacticM Unit)) (extra : Option (TacticM Unit)) (label : String) :
    TacticM Unit := withMainContext do
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  let type := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if type.isAppOf ``Eq then
    if ← tryTactic (evalTactic (← `(tactic| rfl))) then return
  if ← tryTactic (evalTactic (← `(tactic| heap_frame))) then return
  let head ← whnf type
  if head.isAppOf ``And then
    evalTactic (← `(tactic| apply And.intro))
    focusAndDone (discharge guard? extra label)
    focusAndDone (discharge guard? extra label)
    return
  if head.isConstOf ``True then
    evalTactic (← `(tactic| exact True.intro))
    return
  arguments
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  if type.isAppOf ``Eq || type.isAppOf ``LE.le || type.isAppOf ``LT.lt ||
      head.isAppOf ``Nat.le then
    if ← tryTactic (evalTactic (← `(tactic| omega))) then return
    if type.isAppOf ``Eq then
      if let some solve := guard? then
        if ← tryTactic (focusAndDone solve) then return
  if let some solve := extra then
    if ← tryTactic (focusAndDone solve) then return
  unless ← tryTactic (evalTactic (← `(tactic| buffer_frame))) do
    throwError "could not establish this part of the {label}{indentExpr (← getMainTarget)}"

/-- Try a determined leaf in isolation. Preparation can add selected facts,
and the extension may solve each remaining atomic premise. An incomplete
attempt keeps none of the local changes or choices of unknown parameters. -/
def closeWith (label : String) (prepare : TacticM Unit)
    (extra : Option (TacticM Unit)) (guard? : Option (TacticM Unit) := none)
    (structural : Lean.Expr → Bool := fun _ => false) : TacticM Unit :=
    withoutRecover <| focusAndDone <| withMainContext do
  let type := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if type.hasExprMVar || structural type || !(← isProp type) then
    throwError "expected a determined {label}"
  let goal ← getMainGoal
  let proof ← withNewMCtxDepth do
    let pending ← mkFreshExprSyntheticOpaqueMVar type
    setGoals [pending.mvarId!]
    prepare
    unpack
    discharge guard? extra label
    let proof ← instantiateMVars pending
    if proof.hasExprMVar then throwError "unresolved {label}"
    pure proof
  goal.assign proof
  setGoals []

end Complexity.Language.SourceInput
