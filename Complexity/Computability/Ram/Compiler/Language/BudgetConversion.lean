/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionBudgetOn
import Lean.Meta.Transform

/-!
# Matching projections of checked resource bounds

A caller can use a helper's inferred price while its recurrence names
the cost of the same body plus initialization. Keep the recurrence
symbolic. Compare the complete operands of existing charges for the
same callee by conversion. Never run a search for a sufficient price.
-/

namespace Ram.LanguageCompiler.BoundArithmetic

open Lean Meta

/-- Only expose literal packages and local let bindings. In particular,
never reduce a recursive work function to determine the field value. -/
private def localField? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let work := e.isAppOfArity ``FunctionBudgetOn.work 5
  unless work || e.isAppOfArity ``FunctionBudgetOn.depth 5 do return none
  let mut pack := e.appArg!.consumeMData
  if pack.isFVar then
    let some value := (← pack.fvarId!.getDecl).value? | return none
    pack := value.consumeMData.headBeta.consumeMData
  unless pack.isAppOfArity ``FunctionBudgetOn.mk 7 do return none
  return some (if work then pack.getAppArgs[4]! else pack.getAppArgs[5]!)

/-- Recognize the predicate of a resource subtype without unfolding
the proof, the program, or any other natural-number subtype. -/
private def projection (e : Lean.Expr) (kind : Name) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Subtype.val 3 && e.getAppArgs[0]!.isConstOf ``Nat &&
    ((mkApp e.getAppArgs[1]! (mkNatLit 0)).headBeta.consumeMData.isAppOf kind)

private def samePrice (a b : Lean.Expr) : MetaM Bool := withNewMCtxDepth do
  let x := a.getAppArgs
  let y := b.getAppArgs
  if x[3]! == y[3]! || projection y[3]! ``FunctionCostBound then return false
  unless ← isDefEq x[1]! y[1]! do return false
  unless ← isDefEq x[2]! y[2]! do return false
  isDefEq x[3]! y[3]!

/-- The caller checks the entire result by `replaceTargetDefEq`.
Only expand a projection if the equality is needed at this comparison. -/
def convertBudgets (target : Lean.Expr) : MetaM Lean.Expr := do
  let basic ← Meta.transform target (pre := fun e => do
    if e.hasLooseBVars || e.hasMVar then return .continue
    if let some field ← localField? e then return .done field
    if projection e ``FunctionDepthBound then
      if ← withNewMCtxDepth <| isDefEq e (mkNatLit 0) then return .done (mkNatLit 0)
    return .continue)
  let mut seen : ExprSet := {}
  let mut calls := #[]
  repeat
    let some c := basic.find? (fun e => e.isAppOfArity ``callCost 4 &&
      !e.hasLooseBVars && !e.hasMVar && !seen.contains e) | break
    seen := seen.insert c
    calls := calls.push c
  if calls.size < 2 then return basic
  Meta.transform basic (pre := fun e => do
    if e.isAppOfArity ``callCost 4 && projection e.appArg! ``FunctionCostBound &&
        !e.hasLooseBVars && !e.hasMVar then
      for c in calls do
        if ← samePrice e c then return .done c
    return .continue)

end Ram.LanguageCompiler.BoundArithmetic
