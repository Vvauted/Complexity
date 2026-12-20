/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic
import Complexity.Computability.Ram.Compiler.Language.WorkDepthCalls
import Complexity.Computability.Ram.Compiler.Language.Linking.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.Linking.Tactic
import Complexity.Language.Heap.Automation

/-!
# Precondition proofs at consecutive source calls

`ram_call_input` closes one determined proposition from local facts. Project
the current arguments and conjunctions, then reuse arithmetic, actual read
evidence and supplied frames. Missing facts cause the whole attempt to fail.

`ram_source_calls using [(resource, spec), ...]` uses one pair of contracts
at each successive call. Each continuation runs at the actual returned heap.
On a paired work and depth goal, specify consecutive calls at the start of
the statement. The final continuation is priced by the structural rules.
For functions imported from one table add `via embedding` to the whole chain.
Unsolved mathematical premises stay visible. Stop at a choice
of continuations and use the individual `ram_source_call` rule there.
-/

namespace Ram.LanguageCompiler.CallInputs

open Lean Meta Elab Tactic

/-- Keep the original packed hypothesis. Its projections are local to the
proof of this input. Do not unfold arbitrary representation predicates. -/
private partial def components (fact : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type ← withReducible (whnf (← inferType fact))
  unless type.isAppOf ``And do return #[fact]
  return (← components (← mkAppM ``And.left #[fact])) ++
    (← components (← mkAppM ``And.right #[fact]))

private def unpack : TacticM Unit := liftMetaTactic fun initial => initial.withContext do
  let mut goal := initial
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if type.hasExprMVar || !(← isProp type) then continue
    unless (← withReducible (whnf type)).isAppOf ``And do continue
    for fact in ← components decl.toExpr do
      let (_, g) ← goal.note (← mkFreshUserName `input) fact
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

private def structural (type : Lean.Expr) : Bool :=
  type.isAppOf ``RealizationWP || type.isAppOf ``StmtCostBound || type.isAppOf ``StmtWorkDepth

private partial def discharge (extra : Option (TacticM Unit)) (label : String) :
    TacticM Unit := withMainContext do
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  let type := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if type.isAppOf ``Eq then
    if ← tryTactic (evalTactic (← `(tactic| rfl))) then return
  if ← tryTactic (evalTactic (← `(tactic| heap_frame))) then return
  let head ← whnf type
  if head.isAppOf ``And then
    evalTactic (← `(tactic| apply And.intro))
    Ram.LanguageCompiler.Tactic.onGoals (discharge extra label)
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
      if ← tryTactic (focusAndDone Ram.LanguageCompiler.Tactic.closeBranchGuard) then return
  if let some solve := extra then
    if ← tryTactic (focusAndDone solve) then return
  unless ← tryTactic (evalTactic (← `(tactic| buffer_frame))) do
    throwError "could not establish this part of the {label}{indentExpr (← getMainTarget)}"

/-- Try a determined leaf in isolation. Preparation can add selected facts,
and the extension may solve each remaining atomic premise. An incomplete
attempt keeps none of the local changes or choices of unknown parameters. -/
def closeWith (label : String) (prepare : TacticM Unit)
    (extra : Option (TacticM Unit)) : TacticM Unit :=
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
    discharge extra label
    let proof ← instantiateMVars pending
    if proof.hasExprMVar then throwError "unresolved {label}"
    pure proof
  goal.assign proof
  setGoals []

private def close : TacticM Unit :=
  closeWith "source call precondition" (pure ()) none

/-- Prove one supplied contract's input. The entire goal is left to the
caller if any premise needs additional mathematical or heap evidence. -/
elab "ram_call_input" : tactic => close

/-- Expose only the actual returned value, heap and postcondition in
the continuation of a paired rule. Leave arbitrary quantified preconditions
to the author. -/
private def openPost : TacticM Unit := withMainContext do
  let type ← instantiateMVars (← getMainTarget)
  let premise ← isProp type
  if type.isForall && (← forallTelescope type fun _ t => pure (t.isAppOf ``StmtWorkDepth)) then
    evalTactic (← `(tactic| intro _ _ _))
  if premise then Ram.LanguageCompiler.Tactic.normalizeValues

private def pairedCall (resource specification : TSyntax `term) : TacticM Unit := focus do
  let stmt ← Ram.LanguageCompiler.Tactic.exposeStatement 4
  if stmt.isAppOf ``Complexity.Language.Stmt.call then
    evalTactic (← `(tactic| apply StmtWorkDepth.call_of_spec $resource $specification))
  else if stmt.isAppOf ``Complexity.Language.Stmt.seq then
    evalTactic (← `(tactic| apply StmtWorkDepth.call_seq_uniform $resource $specification))
  else
    throwError "expected a value-binding or discarded-result call"
  Ram.LanguageCompiler.Tactic.onGoals openPost

/-- A final straight-line continuation sets its prices by the ordinary
statement rules. The two comparisons belong to the enclosing call chain. -/
private def finishChain : TacticM Unit := do
  Ram.LanguageCompiler.Tactic.onGoals do
    let type ← instantiateMVars (← getMainTarget)
    if type.isAppOf ``StmtWorkDepth then
      WorkDepthTactic.inferBounds #[]
      Ram.LanguageCompiler.Tactic.onGoals do
        discard <| tryTactic close
  Ram.LanguageCompiler.Tactic.onGoals do
    discard <| tryTactic (evalTactic (← `(tactic| ram_bound)))

private def sourceCalls (pairs : Array (TSyntax `term))
    (embedding : Option (TSyntax `term)) : TacticM Unit :=
    withoutRecover <| focus do
  let initial := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  let paired := initial.isAppOf ``StmtWorkDepth
  if paired then evalTactic (← `(tactic| apply StmtWorkDepth.mono))
  for pair in pairs do
    let `(term| ($resource, $specification)) := pair
      | throwErrorAt pair "expected (resource, specification)"
    let mut next := none
    for g in ← getUnsolvedGoals do
      let type := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
      if structural type then
        if next.isSome then
          throwErrorAt pair "multiple continuations. Select a branch before applying a call"
        next := some g
    let some selected := next
      | throwErrorAt pair "no remaining source call for these contracts"
    Ram.LanguageCompiler.Tactic.onGoals do
      if (← getMainGoal) == selected then
        match paired, embedding with
        | true, none => pairedCall resource specification
        | true, some bridge =>
          let r ← `(ram_source_imported% (FunctionWorkDepth.renameCalls $bridge $resource))
          let s ← `(ram_source_imported%
            (Complexity.Language.FunctionTotal.renameCalls $bridge $specification))
          pairedCall r s
        | false, none =>
          evalTactic (← `(tactic| ram_source_call using $resource, $specification))
        | false, some bridge =>
          evalTactic (← `(tactic| ram_source_call using ($resource), ($specification) via $bridge))
        Ram.LanguageCompiler.Tactic.onGoals do
          discard <| tryTactic close
  if paired then finishChain

/-- Compose explicitly selected source call contracts, in execution order.
An unresolved input remains a goal at the heap where the call takes place. -/
syntax "ram_source_calls" " using " "[" term,+ "]" (" via " term:max)? : tactic

elab_rules : tactic
  | `(tactic| ram_source_calls using [$pairs,*] $[via $embedding]?) =>
    sourceCalls pairs.getElems embedding

end Ram.LanguageCompiler.CallInputs
