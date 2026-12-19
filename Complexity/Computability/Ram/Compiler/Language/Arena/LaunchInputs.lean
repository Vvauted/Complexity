/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionExecution
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Complexity.Language.Representation.List
import Complexity.Language.Rooted.Observation

/-!
# Input checks for preloaded invocations

`arena_launch` decomposes a determined launch or an individual argument
check. It uses the typed environment constructors to expose head and tail
obligations. A successful access, a view observation or a represented list
can supply an object root. Contents also supply the descriptor length.
Word ranges, machine capacity and the actual
arena remain independent obligations.
-/

namespace Ram.LanguageCompiler.LaunchInputs

open Complexity.Language Lean Meta Elab Tactic

/-- Collect a consequence only when all its arguments were determined
by the supplied observation. Preserve the original proof as well. -/
private def collect (facts : Array Lean.Expr) (rule : Name) (proof : Lean.Expr) :
    MetaM (Array Lean.Expr) := do
  let some fact ← observing? (withNewMCtxDepth do
    let fact ← instantiateMVars (← mkAppM rule #[proof])
    if fact.hasMVar then failure
    pure fact) | return facts
  return facts.push fact

private def observations : TacticM Unit := withMainContext do
  let mut facts := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let h := decl.toExpr
    let type := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    if type.hasExprMVar then continue
    if type.isAppOf ``FunctionCapacity then
      facts ← collect facts ``FunctionCapacity.positive h
    else if type.isAppOf ``Buffer.Valid then
      facts ← collect facts ``Buffer.Valid.rooted h
    else if type.isAppOf ``Buffer.Contents then
      facts ← collect facts ``Buffer.Contents.valid h
      facts ← collect facts ``Buffer.Contents.size_eq h
    else if type.isAppOf ``Representation.Rel || type.isAppOf ``NodeRef.Contents then
      facts ← collect facts ``Representation.list_rooted h
    else if let some (_, lhs, rhs) := type.eq? then
      if lhs.isAppOf ``Complexity.Language.Heap.read && rhs.isAppOf ``Except.ok then
        facts ← collect facts ``Buffer.valid_of_read h
      else if lhs.isAppOf ``Complexity.Language.Heap.write && rhs.isAppOf ``Except.ok then
        facts ← collect facts ``Buffer.valid_of_write h
        facts ← collect facts ``Complexity.Language.Heap.shapeExtends_write h
      else if lhs.isAppOf ``Complexity.Language.Heap.node? && rhs.isAppOf ``Option.some then
        facts ← collect facts ``NodeRef.rooted_of_node? h
  let mut derived := #[]
  for fact in facts do
    if (← inferType fact).isAppOf ``Buffer.Valid then
      derived ← collect derived ``Buffer.Valid.rooted fact
  for proof in facts ++ derived do
    let (_, next) ← (← getMainGoal).note (← mkFreshUserName `inputFact) proof
    replaceMainGoal [next]

/-- Search only through witnessed shape extensions. Such an edge moves
roots forward. It does not move observations of mutable contents. -/
private partial def root (seen : List Lean.Expr) : TacticM Unit := withMainContext do
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  let target ← instantiateMVars (← getMainTarget)
  if seen.contains target then failure
  let rule ←
    if target.isAppOf ``Buffer.Rooted then pure ``Buffer.Rooted.mono
    else if target.isAppOf ``NodeRef.Rooted then pure ``NodeRef.Rooted.mono
    else if target.isAppOf ``ValueRooted then pure ``ValueRooted.mono
    else failure
  for decl in ← getLCtx do
    let type := decl.type.consumeMData
    unless type.isAppOf ``Complexity.Language.Heap.ShapeExtends do continue
    if type.hasExprMVar then continue
    if ← tryTactic (do
      let proof ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| refine $(mkCIdent rule) ?_ $proof))
      root (target :: seen)) then return
  failure

private def leaf : TacticM Unit := withMainContext do
  if ← tryTactic (root []) then return
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOf ``ValueFits then
    if ← tryTactic (evalTactic (← `(tactic| first
        | (apply ValueFits.option_node; assumption)
        | (apply ValueFits.bool_of_pos; assumption)))) then return
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [ValueRooted, ValueFits, and_true, true_and]))
  Tactic.onGoals do
    evalTactic (← `(tactic| repeat' apply And.intro))
    Tactic.onGoals do
      if ← tryTactic (root []) then return
      discard <| tryTactic (evalTactic (← `(tactic| first
        | exact True.intro
        | exact Nat.two_pow_pos _
        | (apply Nat.one_lt_two_pow; omega)
        | (apply ValueFits.option_node; assumption)
        | omega)))

/-- Each recursive step removes one environment constructor. Do not
fill in an undetermined argument tuple to make it satisfy the checks. -/
private partial def check : TacticM Unit := withMainContext do
  let type := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if type.hasExprMVar then return
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  if type.isAppOf ``FunctionArenaLaunch then
    evalTactic (← `(tactic| apply FunctionArenaLaunch.mk))
    Tactic.onGoals check
  else if type.isAppOf ``EnvFits || type.isAppOf ``Env.Rooted then
    if ← tryTactic (evalTactic (← `(tactic| first
        | exact EnvFits.empty _
        | exact Env.Rooted.empty _))) then return
    let rule := if type.isAppOf ``EnvFits then ``EnvFits.cons else ``Env.Rooted.cons
    if ← tryTactic (do
      liftMetaTactic fun goal => do goal.apply (← mkConstWithFreshMVarLevels rule)
      for pending in ← getUnsolvedGoals do
        let ty ← instantiateMVars (← pending.getType)
        if ty.hasExprMVar || !(ty.isAppOf ``EnvFits || ty.isAppOf ``Env.Rooted ||
            ty.isAppOf ``ValueFits || ty.isAppOf ``ValueRooted) then failure) then
      Tactic.onGoals check
  else if type.isAppOf ``ValueRooted || type.isAppOf ``ValueFits then
    leaf

/-- Expose missing launch premises, including roots and per-value ranges. -/
elab "arena_launch" : tactic => withoutRecover <| focus <| withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  unless target.isAppOf ``FunctionArenaLaunch || target.isAppOf ``EnvFits ||
      target.isAppOf ``Env.Rooted || target.isAppOf ``ValueFits ||
      target.isAppOf ``ValueRooted do
    throwError "arena_launch expects a launch or a typed argument range or root check"
  if target.hasExprMVar then
    throwError "arena_launch requires determined launch inputs"
  observations
  check

end Ram.LanguageCompiler.LaunchInputs
