/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallInputs

/-!
# Uniform upper bounds for a continuation

The return of a call can determine a size in the next price, even after
simplifying that price. A theorem about that size can give a uniform
inequality. Look only inside the inferred cost, use the actual postcondition
to prove the theorem's premises, then transport the inequality through a
fixed set of monotone operations. The allowance is used only to read the
scope in which the price must be expressed.
-/

namespace Ram.LanguageCompiler.PriceBound

open Lean Meta Elab Tactic

/-- The list is explicit. A rule may have data parameters determined by
its left operand and premises justified at the current call. -/
def rules (terms : Array (TSyntax `term)) : TacticM (Array Lean.Expr) :=
    withMainContext do
  terms.mapM fun term => do
    let proof ← instantiateMVars (← elabTerm term none)
    let type ← instantiateMVars (← inferType proof)
    let result := type.getForallBody.consumeMData.headBeta.consumeMData
    unless !proof.hasMVar && result.isAppOfArity ``LE.le 4 &&
        result.getAppArgs[0]!.isConstOf ``Nat do
      throwErrorAt term "expected a fully specified theorem of the form ∀ …, lhs ≤ rhs over Nat"
    return proof

private def escapes (scope : LocalContext) (e : Lean.Expr) : Bool :=
  e.hasFVar && (e.find? fun t => t.isFVar && !scope.contains t.fvarId!).isSome

/-- Solve only determined propositional premises. Never use the desired
caller budget as a value for a theorem parameter. -/
private def specialize (scope : LocalContext) (rule price : Lean.Expr) :
    TacticM Lean.Expr := withNewMCtxDepth do
  let (args, _, conclusion) ← forallMetaTelescope (← inferType rule)
  let t := conclusion.consumeMData.headBeta.consumeMData
  unless ← withReducible <| isDefEq t.appFn!.appArg! price do failure
  let hi ← instantiateMVars t.appArg!
  if hi.hasMVar || escapes scope hi then failure
  let saved ← getGoals
  try
    for a in args do
      if ← a.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType a)
      if ty.hasExprMVar || !(← isProp ty) then failure
      setGoals [a.mvarId!]
      CallInputs.closeWith "price bound premise" (pure ()) none
  finally
    setGoals saved
  let h ← instantiateMVars (mkAppN rule args)
  if h.hasMVar then failure
  return h

private def reflexive (e : Lean.Expr) : MetaM Lean.Expr := mkAppM ``Nat.le_refl #[e]

/-- Follow only cost operands with a known monotonicity theorem. In
particular, do not rewrite under a test, a subtraction, an index, a
program definition or a function identifier. -/
private partial def liftBound (scope : LocalContext) (rs : Array Lean.Expr)
    (price : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let e := price.consumeMData.headBeta.consumeMData
  if !escapes scope e then return none
  for r in rs do
    if let some h ← Tactic.tryCatchRestore (some <$> specialize scope r e)
        (fun _ => pure none) then return some h
  if e.isAppOfArity ``callCost 4 then
    let args := e.getAppArgs
    let some h ← liftBound scope rs args[3]! | return none
    let mono ← mkAppM ``callCost_mono #[args[1]!, args[2]!]
    return some (← mkAppM' mono #[h])
  if e.isAppOfArity ``Nat.succ 1 then
    let some h ← liftBound scope rs e.appArg! | return none
    return some (← mkAppM ``Nat.succ_le_succ #[h])
  let some rule := binaryRule? e | return none
  let a := e.appFn!.appArg!
  let b := e.appArg!
  let x ← liftBound scope rs a
  let y ← liftBound scope rs b
  if x.isNone && y.isNone then return none
  let first ← x.getDM (reflexive a)
  let second ← y.getDM (reflexive b)
  return some (← mkAppM rule #[first, second])
where
  binaryRule? (e : Lean.Expr) : Option Name := do
    if e.isAppOfArity ``Nat.add 2 || e.isAppOfArity ``HAdd.hAdd 6 then return ``Nat.add_le_add
    if e.isAppOfArity ``Nat.mul 2 || e.isAppOfArity ``HMul.hMul 6 then return ``Nat.mul_le_mul
    if e.isAppOfArity ``Nat.max 2 || e.isAppOfArity ``Max.max 4 then return ``max_le_max
    none

/-- A numerical allowance already chosen by the author stays intact.
When inference is still open, bound only terms that cannot occur at
the earlier metavariable. The checked proof inhabits the old goal. -/
def boundOperand (rs : Array Lean.Expr) (g : MVarId) : TacticM MVarId := g.withContext do
  if rs.isEmpty then return g
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  let rhs := t.appArg!.consumeMData.headBeta.consumeMData
  unless rhs.isMVar do return g
  let scope := (← rhs.mvarId!.getDecl).lctx
  let price := t.appFn!.appArg!
  let some step ← withNewMCtxDepth (liftBound scope rs price) | return g
  let proved ← instantiateMVars (← inferType step)
  let upper := proved.appArg!
  if upper.hasMVar || !(← withNewMCtxDepth <| isDefEq (← mkLE price upper) proved) then
    throwError "could not lift the price bound through this operation{indentExpr price}"
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkLE upper rhs) (← g.getTag)
  g.assign (← mkAppM ``Nat.le_trans #[step, rest])
  return rest.mvarId!

end Ram.LanguageCompiler.PriceBound
