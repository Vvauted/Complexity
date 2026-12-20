/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap
import Lean.Meta.Tactic.Assumption
import Lean.Elab.Tactic.Omega

/-!
# Instantiating an observation at a known load

An indexed observation can choose the mathematical representation
of a result. Its arguments come from the requested address and the
proofs available there. An unbound payload is never supplied by the
continuation. This module knows nothing about a compiler or a price.
-/

namespace Complexity.Language.ReadEvidence

open Lean Meta

/-- The optional arithmetic step is confined to fully specified
natural index inequalities. Never launch it on an arbitrary premise. -/
private def discharge (goal : MVarId) (arith : Bool) : MetaM Unit := do
  if ← goal.assumptionCore then return
  unless arith do failure
  let p ← instantiateMVars (← goal.getType)
  unless (p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4) &&
      p.getAppArgs[0]!.isConstOf ``Nat do failure
  let some contradiction ← goal.falseOrByContra | return
  contradiction.withContext do
    let facts := (← getLocalHyps).toList
    let prf ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    Lean.Elab.Tactic.Omega.omega facts prf.mvarId!
    let h ← mkAuxTheorem (mkConst ``False) (← instantiateMVars prf) (zetaDelta := true)
    contradiction.assign h

/-- Match each argument separately. Reducing two whole reads to
the same outcome would lose the heap and address constraints. -/
private def specialize (read rule : Lean.Expr) (arith : Bool) : MetaM Lean.Expr :=
    withNewMCtxDepth do
  let type ← instantiateMVars (← inferType rule)
  if type.hasMVar || rule.hasMVar then failure
  let (args, _, conclusion) ← forallMetaTelescope type
  let some (_, op, rhs) := conclusion.consumeMData.eq? | failure
  let op := op.consumeMData
  unless op.isAppOfArity ``Heap.read 4 && rhs.isAppOf ``Except.ok do failure
  for x in op.getAppArgs, y in read.getAppArgs do
    unless ← isDefEq x y do failure
  for a in args do
    if ← a.mvarId!.isAssigned then continue
    let premise ← instantiateMVars (← inferType a)
    if premise.hasMVar || !(← isProp premise) then failure
    discharge a.mvarId! arith
  let h ← instantiateMVars (mkAppN rule args)
  if h.hasMVar then failure
  return h

/-- Look up the result at a fully determined read, trying explicit
indexed rules before current contents. Failed attempts cannot set
parameters in a later rule or back-propagate a guessed payload. -/
def lookup? (request : Lean.Expr) (rules : Array Lean.Expr := #[]) (arith := false) :
    MetaM (Option Lean.Expr) := do
  let request := (← instantiateMVars request).consumeMData
  unless request.isAppOfArity ``Heap.read 4 && !request.hasMVar &&
      !request.hasLooseBVars do return none
  for rule in rules do
    if let some h ← observing? (specialize request rule arith) then return some h
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    unless type.isAppOfArity ``Buffer.Contents 4 && !type.hasMVar do continue
    let rule := mkApp (mkAppN (mkConst ``Buffer.Contents.read) type.getAppArgs) decl.toExpr
    if let some h ← observing? (specialize request rule arith) then return some h
  return none

end Complexity.Language.ReadEvidence
