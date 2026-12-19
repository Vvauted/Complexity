/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Lean

/-!
# Uniform affine envelopes over natural costs

`program_envelope` proves `∃ a b : Nat, ∀ ..., cost ≤ a * size + b`.
The coefficient scope is the context before the universal quantifiers.
The size can itself be nonlinear. Sums, maxima, subtraction, division
and scaling by parameters in scope are assembled with checked lemmas.

Use `program_envelope => ...` to introduce the inputs and rewrite the
cost using, for instance, a parsing equation. This is pointwise arithmetic:
even a size of zero must be covered. No eventual estimates are used.
-/

namespace Complexity.AffineEnvelope

private theorem variableBound (n : Nat) : n ≤ 1 * n + 0 := by simp
private theorem fixedBound (n c : Nat) : c ≤ 0 * n + c := by simp

private theorem addBound {x y n a b c d : Nat}
    (hx : x ≤ a * n + b) (hy : y ≤ c * n + d) :
    x + y ≤ (a + c) * n + (b + d) := by
  rw [Nat.add_mul, Nat.add_add_add_comm]
  exact Nat.add_le_add hx hy

private theorem maxBound {x y n a b c d : Nat}
    (hx : x ≤ a * n + b) (hy : y ≤ c * n + d) :
    max x y ≤ max a c * n + max b d := by
  exact Nat.max_le_of_le_of_le
    (Nat.le_trans hx (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      (Nat.le_max_left _ _)))
    (Nat.le_trans hy (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
      (Nat.le_max_right _ _)))

private theorem leftBound (k : Nat) {x n a b : Nat} (hx : x ≤ a * n + b) :
    k * x ≤ k * a * n + k * b := by
  rw [Nat.mul_assoc, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ hx

private theorem rightBound (k : Nat) {x n a b : Nat} (hx : x ≤ a * n + b) :
    x * k ≤ k * a * n + k * b := by
  rw [Nat.mul_comm x k]
  exact leftBound k hx

private theorem subBound (k : Nat) {x n a b : Nat} (hx : x ≤ a * n + b) :
    x - k ≤ a * n + b := Nat.le_trans (Nat.sub_le ..) hx

private theorem divBound (k : Nat) {x n a b : Nat} (hx : x ≤ a * n + b) :
    x / k ≤ a * n + b := Nat.le_trans (Nat.div_le_self ..) hx

open Lean Meta Elab Tactic

/-- Only expressions available before the inputs may be used as coefficients. -/
private def uniform (outer : LocalContext) (e : Expr) : Bool :=
  !e.hasExprMVar && (e.find? fun x => x.isFVar && !outer.contains x.fvarId!).isNone

private def binary? (e : Expr) : Option (Name × Expr × Expr) := do
  let .app (.app f x) y := e | none
  return (← f.getAppFn.constName?, x, y)

private partial def derive (outer : LocalContext) (size expr : Expr)
    (useFacts : Bool := true) : MetaM Expr := do
  let e := expr.consumeMData.headBeta.consumeMData
  if ← isDefEq e size then
    return ← mkAppM ``variableBound #[size]
  if uniform outer e then
    return ← mkAppM ``fixedBound #[size, e]
  -- Try one local comparison at a time. Its right side must be structural:
  -- cyclic or competing estimates cannot send the search into a loop.
  if useFacts then
    for h in ← getLCtx do
      if h.isImplementationDetail || h.type.hasExprMVar then continue
      let some (op, x, y) := binary? h.type.consumeMData | continue
      unless op == ``LE.le || op == ``Nat.le do continue
      if x != e then continue
      if let some result ← observing? (do
        let rhs ← derive outer size y false
        mkAppM ``Nat.le_trans #[h.toExpr, rhs]) then
        return result
  if e.isAppOfArity ``Nat.succ 1 then
    return ← mkAppM ``addBound #[← derive outer size e.appArg! useFacts,
      ← mkAppM ``fixedBound #[size, mkNatLit 1]]
  if let some (op, x, y) := binary? e then
    if op == ``HAdd.hAdd || op == ``Nat.add || op == ``Max.max || op == ``Nat.max then
      let rule := if op == ``Max.max || op == ``Nat.max then ``maxBound else ``addBound
      return ← mkAppM rule #[← derive outer size x useFacts, ← derive outer size y useFacts]
    if op == ``HMul.hMul || op == ``Nat.mul then
      if uniform outer x then return ← mkAppM ``leftBound #[x, ← derive outer size y useFacts]
      if uniform outer y then return ← mkAppM ``rightBound #[y, ← derive outer size x useFacts]
    if op == ``HSub.hSub || op == ``Nat.sub then
      return ← mkAppM ``subBound #[y, ← derive outer size x useFacts]
    if op == ``HDiv.hDiv || op == ``Nat.div then
      return ← mkAppM ``divBound #[y, ← derive outer size x useFacts]
  throwError "no uniform affine bound for {e} in terms of {size}; rewrite the cost or supply a comparison"

private def witness (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``Exists 2 && (← isDefEq target.getAppArgs[0]! (mkConst ``Nat)) do
    throwError "expected two initial existential natural coefficients"
  let p := target.appArg!
  let coeff ← mkFreshExprMVar (mkConst ``Nat)
  let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp p coeff).headBeta
  goal.assign (mkApp4 (mkConst ``Exists.intro [levelOne]) (mkConst ``Nat) p coeff rest)
  return rest.mvarId!

private def fit (prepare : TSyntax `tactic) : TacticM Unit := focus do
  let outer ← (← getMainGoal).withContext getLCtx
  let inner ← witness (← witness (← getMainGoal))
  replaceMainGoal [inner]
  evalTactic prepare
  let [goal] ← getUnsolvedGoals | throwError "prepare a single inequality for program_envelope"
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (op, cost, rhs) := binary? target | throwError "expected a natural inequality"
    unless op == ``LE.le || op == ``Nat.le do throwError "expected a natural inequality"
    let some (_, linear, _) := binary? rhs | throwError "expected a * size + b"
    let some (_, _, size) := binary? linear | throwError "expected a * size + b"
    let proof ← derive outer size cost
    unless ← isDefEq (← inferType proof) target do
      throwError "the derived bound does not match {target}"
    goal.assign proof
  replaceMainGoal []

elab "program_envelope" : tactic => do fit (← `(tactic| intros))
elab "program_envelope" " => " body:tacticSeq : tactic => do
  fit (← `(tactic| ($body:tacticSeq)))

end Complexity.AffineEnvelope
