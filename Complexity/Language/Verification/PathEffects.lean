/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation
import Complexity.Language.Tactic.Access
import Complexity.Language.Tactic.Store
import Complexity.Language.Verification.PathCalls
import Complexity.Language.Verification.PathRules

/-!
# Reached source effects from current views

Use the actual operation required by the WP rule. Construct a new store
only when no supplied equation matches. Keep its returned heap and the
writer's updated contents for the continuation. A later read may use
the history of updates, but only with a proof on the requested heap.
-/

namespace Complexity.Language.SourcePath

open Lean Meta Elab Tactic

/-- Ask the WP rule for its effect without choosing a result. The rule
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
on the current view. The final WP step checks the resulting equation. -/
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

/-- Follow a reached load or store. Keep explicitly selected read rules
first and generate a successor only when the typed operation is known. -/
def accessStep (ctx : MkSimpContextResult) (indexed : Array Lean.Expr)
    (write : Bool) : TacticM MVarId := do
  let rule := if write then ``TotalWP.write else ``TotalWP.read
  let g ← getMainGoal
  if !write then
    if let some next ← observing? (SourceAccess.step g rule ctx (some indexed)) then return next
  let op ← request ctx g rule
  if write then supplyWrite op else supplyRead op
  SourceAccess.step (← getMainGoal) rule ctx none

end Complexity.Language.SourcePath
