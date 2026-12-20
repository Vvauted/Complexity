/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.CallSelection
import Complexity.Language.Tactic.Input

/-!
# Specialize execution evidence at the reached call

A helper can be justified by a family of equations depending on a
proof of a relation. Its result and final heap may occur only in that
relation. In that case find a local witness, checking the call entry
and every remaining side condition. A choice between different
successful specializations belongs to the author.
-/

namespace Complexity.Language.CallEvidence

open Lean Meta Elab Tactic

/-- Entry coordinates before entering a callee. -/
structure Entry where
  program : Lean.Expr
  fn : Lean.Expr
  values : Lean.Expr
  heap : Lean.Expr

/-- Evaluate arguments in the reached locals and take the current heap. -/
def entry (program stmt state : Lean.Expr) : TacticM Entry := do
  let_expr Stmt.call _ _ _ fn args _ := stmt
    | throwError "expected a value-binding call"
  let locals ← mkAppM ``State.locals #[state]
  let heap ← mkAppM ``State.heap #[state]
  -- A generated projection can mention an earlier return that is absent
  -- from the actual value. Remove it before assigning a price parameter.
  let ctx ← SourceGuard.rules
  let reduce := fun e => do
    let (r, _) ← Meta.simp e ctx.ctx ctx.simprocs
    if ← withNewMCtxDepth (isDefEq r.expr e) then pure r.expr else pure e
  return ⟨program, fn, ← reduce (← mkAppM ``Args.eval #[args, locals]), ← reduce heap⟩

private def determined (p : Lean.Expr) : MetaM Bool := do
  for id in ← getMVars p do
    let type ← instantiateMVars (← id.getType)
    if type.hasExprMVar || !(← isProp type) then return false
  return true

private def complete (p : Lean.Expr) (close : TacticM Unit) : TacticM Lean.Expr := do
  let saved ← getGoals
  try
    for id in ← getMVars p do
      if ← id.isAssigned then continue
      let type ← instantiateMVars (← id.getType)
      if type.hasExprMVar || !(← isProp type) || (← id.isReadOnly) then
        throwError "supply the call's undetermined data{indentExpr type}"
      setGoals [id]
      focusAndDone close
    let p ← instantiateMVars p
    if p.hasMVar then throwError "unresolved parameters in call evidence"
    return p
  finally
    setGoals saved

/-- Only user relations can supply a hidden index. Keep ordinary
equalities and inequalities for the determined premise solver. -/
private def witnesses (p : Lean.Expr) : MetaM (Array (MVarId × LocalDecl)) := do
  for id in ← getMVars p do
    if (← id.isReadOnly) || (← id.isAssigned) then continue
    let type ← instantiateMVars (← id.getType)
    unless type.hasExprMVar && (← isProp type) do continue
    let some head := type.getAppFn.constName? | continue
    if [``LT.lt, ``LE.le, ``Eq, ``Ne, ``And, ``Or, ``Exists].contains head then continue
    let mut out := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let localType := (← instantiateMVars decl.type).consumeMData
      if !localType.hasExprMVar && localType.isAppOf head then out := out.push (id, decl)
    unless out.isEmpty do return out
  return #[]

/-- Require each candidate to match the actual call before accepting a
local fact. The search descends through proof binders of the given
theorem, never through definitions of recursive predicates. -/
private partial def resolve (p : Lean.Expr) (accept : Lean.Expr → TacticM Unit)
    (close : TacticM Unit) : TacticM Lean.Expr := do
  checkSystem "specializing a call witness"
  let matchEntry := do accept (← instantiateMVars (← inferType p))
  let fits ← Tactic.tryCatchRestore (matchEntry *> pure true) (fun _ => pure false)
  if fits && (← determined p) then return ← complete p close
  let options ← witnesses p
  if options.isEmpty then
    if !fits then matchEntry
    return ← complete p close
  let old ← saveState
  let mut answer : Option (Lean.Expr × Lean.Expr × Tactic.SavedState) := none
  for (id, localDecl) in options do
    let some chosen ← Tactic.tryCatchRestore (do
        unless ← isDefEq (← id.getType) localDecl.type do failure
        id.assign localDecl.toExpr
        let value ← resolve p accept close
        pure (some value)) (fun _ => pure none) | continue
    let statement ← instantiateMVars (← inferType chosen)
    if let some (_, other, _) := answer then
      unless ← withNewMCtxDepth (isDefEq other statement) do
        throwError "several witnesses fit the same call. Supply a specialized theorem"
    else
      -- Arithmetic subproofs can introduce auxiliary declarations. A
      -- proof can leave a probe only together with its environment.
      answer := some (chosen, statement, ← saveState)
    old.restore
  let some (value, _, state) := answer | throwError "no local witness fits the reached call"
  state.restore
  return value

/-- A recursive hypothesis often has a motive applied at the child
under the initial binders. Expose those extra binders without reducing
the final contract to its quantifier definition. -/
private partial def applyArguments (rule type : Lean.Expr) : MetaM Lean.Expr := do
  checkSystem "specializing a recursive hypothesis"
  let (args, _, result) ← forallMetaTelescope type
  let applied := mkAppN rule args
  let next ← withReducible (whnf result)
  if next.isForall then return ← applyArguments applied next
  return applied

/-- Only the supplied theorem's arguments are inferred. Always return a
closed specialization relative to the original local context. -/
def specialize (hint : TSyntax `term) (accept : Lean.Expr → TacticM Unit)
    (close : TacticM Unit) : TacticM Lean.Expr := withMainContext do
  withNewMCtxDepth do
    let rule ← elabTermForApply hint (mayPostpone := false)
    resolve (← applyArguments rule (← inferType rule)) accept close

private def sameSlot (current : Entry) (program fn : Lean.Expr) : MetaM Unit := do
  unless ← isDefEq fn current.fn <&&> isDefEq program current.program do
    throwError "contract for another program or callee"

/-- Select an ordinary total specification or convert an equation
at these exact arguments and heap. No unfolding of the callee body
or assumption about its output is required. -/
def source (current : Entry) (hint : TSyntax `term) (close : TacticM Unit) :
    TacticM Lean.Expr := withMainContext do
  let matchEntry := fun (type : Lean.Expr) => do
    if let some (_, lhs, _) := type.consumeMData.eq? then
      let some call ← whnfUntil lhs ``Program.eval | throwError "expected a source equation"
      let_expr Program.eval _ program fn args heap := call | failure
      sameSlot current program fn
      unless ← isDefEq heap current.heap <&&> isDefEq args current.values do
        throwError "source equation has different arguments or heap"
    else
      let some spec ← whnfUntil type ``FunctionTotal
        | throwError "expected a total contract or a successful source equation"
      let_expr FunctionTotal _ program fn _ _ := spec | failure
      sameSlot current program fn
  let p ← specialize hint matchEntry close
  let type ← inferType p
  unless type.isAppOf ``Eq do return p
  let some spec ← CallSelection.pointwise? p type
    | throwErrorAt hint "expected a successful source equation"
  return spec

end Complexity.Language.CallEvidence
