/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.AmortizedTransfer
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.ElabTerm

/-!
# Transfer a sequence of machine bounds to a potential argument

Use `amortized_bound using costs potential Φ charge q` for a uniform
charge. Use `charges qs` for a varying family. The cost theorem fixes the
length, steps, scale, units and overhead. The remaining proof is the
per-operation potential inequality in the target number system.
-/

namespace Complexity.AmortizedBound

open Lean Meta Elab Tactic

private structure Price where
  count : Expr
  steps : Expr
  scale : Expr
  units : Expr
  fixed : Expr
  overhead : Expr

private def separate (e : Expr) (head primitive : Name) : Option (Expr × Expr) := do
  let e := e.consumeMData.headBeta.consumeMData
  guard (e.isAppOfArity head 6 || e.isAppOfArity primitive 2)
  return (e.appFn!.appArg!, e.appArg!)

/-- Read an already proved natural bound. Constants must be independent
of the step index. A zero allowance can be omitted by definitional equality. -/
private def priceOf (proof : Expr) : MetaM Price := do
  let type ← instantiateMVars (← inferType proof)
  if type.hasExprMVar then throwError "supply all parameters of the cost theorem"
  forallBoundedTelescope type (some 2) fun vars t => do
    let #[i, hi] := vars | throwError "expected a bound for each index below the length"
    let range ← inferType hi
    let_expr LT.lt _ _ idx m := range | throwError "expected a premise i < m"
    let_expr LE.le ty _ steps price := t.consumeMData.headBeta.consumeMData
      | throwError "expected a step bound over natural numbers"
    unless ty.isConstOf ``Nat && idx == i && (← inferType i).isConstOf ``Nat &&
        !m.containsFVar i.fvarId! do
      throwError "expected a fixed length and natural step counts"
    let (product, b) := (separate price ``HAdd.hAdd ``Nat.add).getD (price, mkNatLit 0)
    let some (k, work) := separate product ``HMul.hMul ``Nat.mul
      | throwError "expected a cost of the form K * (units i + c) + b"
    let (units, c) := (separate work ``HAdd.hAdd ``Nat.add).getD (work, mkNatLit 0)
    for e in #[k, c, b] do
      if e.containsFVar i.fvarId! then
        throwError "the scale and fixed charges must be uniform{indentExpr e}"
    if t.containsFVar hi.fvarId! then
      throwError "express steps and units as functions of the index only"
    return ⟨m, ← mkLambdaFVars #[i] steps, k, ← mkLambdaFVars #[i] units, c, b⟩

private def transfer (cost potential charge : TSyntax `term) (uniform : Bool) :
    TacticM Unit := withoutRecover <| focus <| withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let_expr LE.le ty _ _ _ := target
    | throwError "expected a sum of steps plus scaled final potential bounded from above"
  if target.hasExprMVar then throwError "specify the target budget before applying amortized_bound"
  let proof ← instantiateMVars (← elabTerm cost none)
  if proof.hasMVar then throwErrorAt cost "supply the measured cost theorem with its parameters"
  let p ← priceOf proof
  let rule := mkCIdent (if uniform then ``Finset.sum_range_transfer_const_le
    else ``Finset.sum_range_transfer_le)
  let ty ← Term.exprToSyntax ty
  let m ← Term.exprToSyntax p.count
  let k ← Term.exprToSyntax p.scale
  let c ← Term.exprToSyntax p.fixed
  let b ← Term.exprToSyntax p.overhead
  let steps ← Term.exprToSyntax p.steps
  let units ← Term.exprToSyntax p.units
  let proof ← Term.exprToSyntax proof
  evalTactic (← `(tactic|
    refine le_trans ($rule:ident (α := $ty) (m := $m) (K := $k) (c := $c) (b := $b)
      (steps := $steps) (units := $units) (charge := $charge) (potential := $potential)
      $proof ?_) ?_))
  let [localBound, endpoint] ← getUnsolvedGoals
    | throwError "expected a local potential inequality and a total allowance"
  setGoals [endpoint]
  unless ← tryTactic (focusAndDone do
      evalTactic (← `(tactic| first | exact le_rfl | (apply le_of_eq; ring)))) do
    throwError "the total must include the initial potential and all fixed charges{indentExpr (← endpoint.getType)}"
  setGoals [localBound]

/-- Transfer a verified step bound with a uniform per-operation charge. -/
elab "amortized_bound" " using " cost:term:max &"potential" phi:term:max
    &"charge" q:term:max : tactic => transfer cost phi q true

/-- Transfer a verified step bound with a varying per-operation charge. -/
elab "amortized_bound" " using " cost:term:max &"potential" phi:term:max
    &"charges" qs:term:max : tactic => transfer cost phi qs false

end Complexity.AmortizedBound
