/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Lean.Elab.Tactic.Basic

/-!
# Uniform affine envelopes over natural costs

`program_envelope` proves `∃ a b : Nat, ∀ ..., cost ≤ a * size + b`.
The coefficient scope is the context before the universal quantifiers.
The size can itself be nonlinear. Sums, maxima, subtraction, division
and scaling by parameters in scope are assembled with checked lemmas.

Use `program_envelope => ...` to introduce the inputs, rewrite the cost
or specialize comparisons with `have`. Preparation may also close the
goal if it determines both uniform coefficients. Each branch can use up to two
local inequalities. All bounds must hold even at size zero.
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

/-- Look through metadata, lets, beta redexes and notation without unfolding
arbitrary cost definitions. In particular, both `≤` and `≥` expose `Nat.le`. -/
private partial def expose (e : Expr) : MetaM Expr := do
  let e ← whnfI e
  match_expr e with
  | id _ x => expose x
  | _ => return e

private structure Comparison where
  lhs : Expr
  rhs : Expr
  proof : Expr

private def comparisons : MetaM (Array Comparison) := do
  let mut facts := #[]
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let type ← instantiateMVars h.type
    if type.hasExprMVar then continue
    match_expr ← expose type with
    | Nat.le x y =>
      if x != y then facts := facts.push ⟨← expose x, y, h.toExpr⟩
    | _ => pure ()
  return facts

-- A let-bound cost can occur on both sides of several nested sums. Share
-- successful proofs within one goal, keeping the comparison budget in the key.
private abbrev DeriveM := MonadCacheT (Expr × Nat) Expr MetaM

private def tryComparison (action : DeriveM Expr) : DeriveM (Option Expr) :=
  controlAt MetaM fun run => observing? (run action)

private partial def derive (outer : LocalContext) (facts : Array Comparison)
    (size expr : Expr) (remaining : Nat) : DeriveM Expr :=
  checkCache (expr, remaining) fun _ => do
    let e ← expose expr
    if ← isDefEq e size then
      return ← mkAppM ``variableBound #[size]
    if uniform outer e then
      return ← mkAppM ``fixedBound #[size, e]
    -- Only transitivity consumes the budget. Even with cycles, each branch
    -- tries at most pairs of comparisons before falling back to arithmetic.
    if let fuel + 1 := remaining then
      for h in facts do
        unless ← isDefEq h.lhs e do continue
        if let some result ← tryComparison (do
          let rhs ← derive outer facts size h.rhs fuel
          return ← mkAppM ``Nat.le_trans #[h.proof, rhs]) then
          return result
    let recur := fun x => derive outer facts size x remaining
    match_expr e with
    | Nat.succ x =>
      return ← mkAppM ``addBound #[← recur x, ← mkAppM ``fixedBound #[size, mkNatLit 1]]
    | Nat.add x y => return ← mkAppM ``addBound #[← recur x, ← recur y]
    | Max.max _ _ x y => return ← mkAppM ``maxBound #[← recur x, ← recur y]
    | Nat.mul x y =>
      let x ← expose x
      let y ← expose y
      if uniform outer x then return ← mkAppM ``leftBound #[x, ← recur y]
      if uniform outer y then return ← mkAppM ``rightBound #[y, ← recur x]
    | Nat.sub x y => return ← mkAppM ``subBound #[y, ← recur x]
    | Nat.div x y => return ← mkAppM ``divBound #[y, ← recur x]
    | _ => pure ()
    throwError "no uniform affine bound for {expr} in terms of {size}\n\
      Rewrite the cost or supply a comparison. Each branch can use at most two comparisons."

private def witness (goal : MVarId) : MetaM (Expr × MVarId) := goal.withContext do
  let target ← expose (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``Exists 2 && (← isDefEq target.getAppArgs[0]! (mkConst ``Nat)) do
    throwError "expected two initial existential natural coefficients"
  let p := target.appArg!
  let coeff ← mkFreshExprMVar (mkConst ``Nat)
  let rest ← mkFreshExprSyntheticOpaqueMVar (← expose (mkApp p coeff))
  goal.assign (mkApp4 (mkConst ``Exists.intro [levelOne]) (mkConst ``Nat) p coeff rest)
  return (coeff, rest.mvarId!)

private def fit (prepare : TSyntax `tactic) : TacticM Unit := focus do
  let outer ← (← getMainGoal).withContext getLCtx
  let (a, rest) ← witness (← getMainGoal)
  let (b, inner) ← witness rest
  replaceMainGoal [inner]
  evalTactic prepare
  match ← getUnsolvedGoals with
  | [] => pure () -- For example, `rw` can finish by reflexivity.
  | [goal] => goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let_expr Nat.le cost rhs := ← expose target | throwError "expected a natural inequality"
    let_expr Nat.add linear _ := ← expose rhs | throwError "expected a * size + b"
    let_expr Nat.mul _ size := ← expose linear | throwError "expected a * size + b"
    let proof ← withNewMCtxDepth do
      let facts ← comparisons
      let size ← expose size
      -- Comparing a cost with an unrelated subterm of its own bound can
      -- evaluate a large fixed charge. First search with notation and
      -- instances exposed, then retry for matches that need ordinary defs.
      let search := (derive outer facts size cost 2).run
      withReducibleAndInstances search <|> search
    unless ← isDefEq (← inferType proof) target do
      throwError "the derived bound does not match {target}"
    goal.assign proof
  | _ => throwError "prepare a single inequality for program_envelope"
  unless uniform outer (← instantiateMVars a) && uniform outer (← instantiateMVars b) do
    throwError "could not infer both uniform coefficients in a * size + b"
  if (← instantiateMVars (mkMVar inner)).hasExprMVar then
    throwError "unfinished proof in program_envelope"
  setGoals []

elab "program_envelope" : tactic => do fit (← `(tactic| intros))
elab "program_envelope" " => " body:tacticSeq : tactic => do
  fit (← `(tactic| ($body:tacticSeq)))

end Complexity.AffineEnvelope
