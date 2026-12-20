/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.ReadOption
import Complexity.Language.Tactic.Guard
import Lean.Meta.Tactic.Apply

/-!
# Typed heap effects at a reached instruction

This step is shared by the total source proof and the conditional
work and depth proof. The source rule determines the next state and
the compiler rule determines its price. Both must use an observation
with the same typed inputs and the actual result.
-/

namespace Complexity.Language.SourceAccess

open Lean Meta Elab Tactic

/-- A successful mathematical lookup carries both the bound and the
selected element. It applies to the same index, array, view and heap.
An equation about a different array at the same index is not enough. -/
private def point? (op : Lean.Expr) : MetaM (Option Lean.Expr) := withNewMCtxDepth do
  let_expr Heap.read _ _ _ index := op | return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let fact := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    let some (_, lhs, rhs) := fact.eq? | continue
    let lhs := lhs.consumeMData
    if fact.hasMVar || !lhs.isAppOf ``GetElem?.getElem? ||
        !rhs.consumeMData.isAppOf ``Option.some then continue
    unless ← isDefEq index lhs.appArg! do continue
    for contents in ← getLCtx do
      if contents.isImplementationDetail then continue
      let type := (← instantiateMVars contents.type).consumeMData.headBeta.consumeMData
      let_expr Buffer.Contents kind buffer heap array := type | continue
      if type.hasMVar then continue
      unless ← SourceGuard.sameRead op (mkApp4 (mkConst ``Heap.read) heap kind buffer index) do
        continue
      unless ← isDefEq array lhs.appFn!.appArg! do continue
      if let some h ← observing? (mkAppM ``Buffer.Contents.read_of_getElem?_eq_some
          #[contents.toExpr, decl.toExpr]) then return some h
  return none

/-- The supplied rule creates exactly one local output, an equation for
the operation and one continuation. The rule can also introduce prices
which are determined by the continuation. No operation input can be a
hole. Only the new output is assigned from a successful observation. -/
def step (g : MVarId) (rule : Name) (ctx : MkSimpContextResult)
    (indexed : Option (Array Lean.Expr)) : MetaM MVarId := g.withContext do
  let [effect, next] ← g.apply (mkConst rule) { newGoals := .nonDependentOnly } | failure
  supply effect
  return next
where
  supply (effect : MVarId) : MetaM Unit := do
    let type ← instantiateMVars (← effect.getType)
    let some (_, lhs, rhs) := type.eq? | failure
    let lhs := lhs.consumeMData
    let_expr Except.ok _ _ value := rhs | failure
    let .mvar witness := value | failure
    if lhs.hasMVar then failure
    for decl in ← getLCtx do
      let seen := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
      let some (_, op, ok) := seen.eq? | continue
      if seen.hasMVar || !ok.isAppOf ``Except.ok then continue
      unless ← SourceGuard.sameAccess lhs op.consumeMData do continue
      unless (← isDefEq type seen) && (← witness.isAssigned) do failure
      effect.assign decl.toExpr
      return
    if let some rules := indexed then
      let (simple, _) ← Meta.simp lhs ctx.ctx ctx.simprocs
      let read ← SourceGuard.readAddress simple.expr
      unless ← SourceGuard.sameRead lhs read do failure
      let rules := match ← point? read with
        | some h => rules.push h
        | none => rules
      if let some h ← ReadEvidence.lookup? read rules (arith := true) then
        unless (← isDefEq type (← inferType h)) && (← witness.isAssigned) do failure
        effect.assign h
        return
    throwError "missing successful observation for {lhs}"

end Complexity.Language.SourceAccess
