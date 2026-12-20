/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation
import Complexity.Language.Tactic.Access
import Complexity.Language.Tactic.Store
import Lean.Meta.Transform

/-!
# Reached source effects from current views

The source WP and the conditional bound both determine which
heap operation the next proof rule requires. Construct a new store
only when no supplied equation matches. Keep its returned heap and the
writer's updated contents for the continuation. A later read may use
the history of updates, but only with a proof on the requested heap.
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
def prepareFact (ctx : MkSimpContextResult) (p : Lean.Expr) : MetaM Lean.Expr := do
  if p.hasMVar then return p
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

/-- Ask the structural rule for its effect without choosing a result. The rule
can introduce local holes, none of which may occur in the request. -/
private def request (ctx : MkSimpContextResult) (g : MVarId) (rule : Name) :
    MetaM Lean.Expr := g.withContext <| withoutModifyingState do
  let [effect, _] ← g.apply (mkConst rule) { newGoals := .nonDependentOnly } | failure
  let type ← instantiateMVars (← effect.getType)
  let some (_, lhs, _) := type.eq? | failure
  let lhs := lhs.consumeMData
  if lhs.hasMVar || lhs.hasLooseBVars then failure
  let (simple, _) ← Meta.simp lhs ctx.ctx ctx.simprocs
  -- Use the same projections as the helper's postcondition. In an
  -- abstract argument environment these need not reduce to variables.
  let named ← projectArguments simple.expr
  let op ← SourceGuard.readAddress named
  unless ← SourceGuard.sameAccess lhs op do failure
  return op

private def note (name : Name) (value : Lean.Expr) : TacticM Unit := do
  let (_, next) ← (← getMainGoal).note (← mkFreshUserName name) value
  replaceMainGoal [next]

/-- Keep a supplied write usable by later view history when a snapshot
was available. Missing contents cannot invalidate an explicit store. -/
private def remember (write : Lean.Expr) : TacticM Unit := withMainContext do
  let type ← instantiateMVars (← inferType write)
  let some (_, lhs, _) := type.eq? | failure
  let_expr Heap.write h _ xs _ _ := lhs.consumeMData | failure
  let some seen ← ViewHistory.derive? xs h | failure
  let step ← mkAppM ``Buffer.CellUpdate.of_write #[seen, write]
  note `updatedView (← mkAppM ``Buffer.CellUpdate.contents #[step])
  note `cellUpdate step

private def supplyWrite (op : Lean.Expr) : TacticM Unit := withMainContext do
  for decl in ← getLCtx do
    let t := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    let some (_, lhs, rhs) := t.eq? | continue
    if t.hasMVar || !rhs.isAppOf ``Except.ok then continue
    if ← SourceGuard.sameAccess op lhs.consumeMData then
      discard <| tryTactic (remember decl.toExpr)
      return
  SourceStore.obtainWrite op (mkIdent (← mkFreshUserName `nextHeap))
    (mkIdent (← mkFreshUserName `written)) (mkIdent (← mkFreshUserName `updatedView))

/-- Look for a prior value with a proved frame, then for an observation
on the current view. The final structural step checks the resulting equation. -/
private def supplyRead (op : Lean.Expr) : TacticM Unit := withMainContext do
  if let some (_, h) ← FrameAutomation.framedRead? op then
    note `loaded h
    return
  let_expr Heap.read heap _ xs index := op | failure
  let some seen ← ViewHistory.derive? xs heap | failure
  let type ← instantiateMVars (← inferType seen)
  let_expr Buffer.Contents _ _ _ array := type | failure
  let bound ← SourceStore.indexBound seen index array
  note `loaded (← mkAppM ``Buffer.Contents.read #[seen, bound])

/-- Obtain the effect demanded by a load or store rule with one
continuation. Use the same input evidence on a total source path and
when pricing the prefix of a call. The rule supplies its own conclusion. -/
def advanceAccess (ctx : MkSimpContextResult) (rule : Name) (write : Bool)
    (indexed : Array Lean.Expr := #[]) : TacticM MVarId := do
  let g ← getMainGoal
  if !write then
    if let some next ← observing? (SourceAccess.step g rule ctx (some indexed)) then return next
  let op ← request ctx g rule
  if write then supplyWrite op else supplyRead op
  SourceAccess.step (← getMainGoal) rule ctx none

end Complexity.Language.SourcePath
