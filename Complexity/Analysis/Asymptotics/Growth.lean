/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Positivity
import Lean.Meta.Tactic.Simp.Main

/-!
# Comparing growth rates

`growth_bound` combines mathlib `IsBigO` proofs on real-valued functions.
It pushes natural casts through arithmetic on both sides and in local or supplied
bounds. Products can give their factors different targets. An increase in power
or an extra factor on the right needs a proof that the extra growth absorbs one.

This is arithmetic on functions. No interpretation of the functions as costs,
or of the filter as an input distribution, is required.
-/

namespace Asymptotics.Growth

open Filter

variable {α : Type*} {l : Filter α} {f g u v : α → ℝ}

private theorem one_nat :
    (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun n => (n : ℝ)) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [norm_one, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hn

private theorem one_real :
    (fun _ : ℝ => (1 : ℝ)) =O[atTop] (fun x => x) := by
  apply IsBigO.of_norm_eventuallyLE
  simpa only [norm_one] using (eventually_ge_atTop (1 : ℝ))

private theorem constant (c : ℝ) (h : (fun _ => (1 : ℝ)) =O[l] g) :
    (fun _ => c) =O[l] g := by
  simpa only [mul_one] using h.const_mul_left c

private theorem mul_const (c : ℝ) (h : f =O[l] g) :
    (fun x => f x * c) =O[l] g := by
  simpa only [mul_comm] using h.const_mul_left c

private theorem maximum (hf : f =O[l] g) (hu : u =O[l] g) :
    (fun x => max (f x) (u x)) =O[l] g := by
  apply IsBigO.trans _ (hf.prod_left hu).norm_left
  apply IsBigO.of_norm_le
  intro x
  simp only [Real.norm_eq_abs, Prod.norm_mk]
  rcases le_total (f x) (u x) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

private theorem add_left (h : f =O[l] g) (hg : ∀ x, 0 ≤ g x) (hu : ∀ x, 0 ≤ u x) :
    f =O[l] (fun x => g x + u x) :=
  h.trans <| IsBigO.of_norm_le fun x => by
    rw [Real.norm_of_nonneg (hg x)]
    exact le_add_of_nonneg_right (hu x)

private theorem add_right (h : f =O[l] u) (hg : ∀ x, 0 ≤ g x) (hu : ∀ x, 0 ≤ u x) :
    f =O[l] (fun x => g x + u x) := by
  simpa only [add_comm] using add_left h hu hg

private theorem max_left (h : f =O[l] g) (hg : ∀ x, 0 ≤ g x) :
    f =O[l] (fun x => max (g x) (u x)) :=
  h.trans <| IsBigO.of_norm_le fun x => by
    rw [Real.norm_of_nonneg (hg x)]
    exact le_max_left _ _

private theorem max_right (h : f =O[l] u) (hu : ∀ x, 0 ≤ u x) :
    f =O[l] (fun x => max (g x) (u x)) := by
  simpa only [max_comm] using max_left (u := g) h hu

private theorem mul_swap (h : f =O[l] v) (k : u =O[l] g) :
    (fun x => f x * u x) =O[l] (fun x => g x * v x) := by
  simpa only [mul_comm] using h.mul k

private theorem mul_left (h : f =O[l] g) (k : (fun _ => (1 : ℝ)) =O[l] v) :
    f =O[l] (fun x => g x * v x) := by
  simpa only [mul_one] using h.mul k

private theorem mul_right (h : f =O[l] v) (k : (fun _ => (1 : ℝ)) =O[l] g) :
    f =O[l] (fun x => g x * v x) := by
  simpa only [one_mul] using k.mul h

private theorem mul_pow (i j : ℕ) {α : Type*} {l : Filter α} {f g u : α → ℝ}
    (h : f =O[l] (fun x => g x ^ i)) (k : u =O[l] (fun x => g x ^ j)) :
    (fun x => f x * u x) =O[l] (fun x => g x ^ (i + j)) := by
  simpa only [pow_add] using h.mul k

private theorem one_pow_right {j : ℕ} (k : (fun _ => (1 : ℝ)) =O[l] g) :
    (fun _ => (1 : ℝ)) =O[l] (fun x => g x ^ j) := by
  simpa only [one_pow] using k.pow j

private theorem pow_le {i j : ℕ} (h : f =O[l] g)
    (k : (fun _ => (1 : ℝ)) =O[l] g) (hle : i ≤ j) :
    (fun x => f x ^ i) =O[l] (fun x => g x ^ j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa only [pow_add, mul_one] using (h.pow i).mul (one_pow_right (j := d) k)

private theorem to_pow {j : ℕ} (h : f =O[l] g)
    (k : (fun _ => (1 : ℝ)) =O[l] g) (hle : 1 ≤ j) :
    f =O[l] (fun x => g x ^ j) := by
  simpa only [pow_one] using pow_le h k hle

-- Put the parameter inferred from the goal after the supplied proof.
private theorem from_bound (h : f =O[l] g) {t : α → ℝ} (k : g =O[l] t) : f =O[l] t :=
  h.trans k

private theorem to_bound (h : f =O[l] g) {t : α → ℝ} (k : t =O[l] f) : t =O[l] g :=
  k.trans h

open Lean Meta Elab Tactic

private def normalization : MetaM Simp.Context := do
  let mut rules := ({} : SimpTheorems).addDeclToUnfoldCore ``id
    |>.addDeclToUnfoldCore ``Function.comp
  for name in [``Pi.add_def, ``Pi.mul_def, ``Pi.pow_def, ``Pi.zero_def, ``Pi.one_def,
      ``Nat.cast_add, ``Nat.cast_max, ``Nat.cast_mul, ``Nat.cast_pow,
      ``Nat.cast_succ, ``Nat.cast_zero, ``Nat.cast_one, ``Nat.cast_ofNat,
      ``pow_zero, ``pow_one, ``one_mul, ``mul_one, ``zero_mul, ``mul_zero] do
    rules ← rules.addConst name
  rules ← rules.addConst ``pow_two (inv := true)
  Simp.mkContext (simpTheorems := #[rules])

private structure Bound where
  proof : Expr
  type : Expr
  lhs : Expr
  rhs : Expr
  deriving Inhabited

private def collect (ctx : Simp.Context) (terms : Array (TSyntax `term)) (filter : Expr) :
    TacticM (Array Bound) := do
  let mut proofs ← terms.mapM fun t => do
    let proof ← instantiateMVars (← elabTerm t none)
    let type ← instantiateMVars (← inferType proof)
    unless type.isAppOf ``IsBigO && !proof.hasMVar && !type.hasMVar do
      throwErrorAt t "expected a fully instantiated IsBigO proof"
    return proof
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && decl.type.isAppOf ``IsBigO then
      proofs := proofs.push decl.toExpr
  let mut bounds : Array Bound := #[]
  for proof in proofs do
    let proof ← instantiateMVars proof
    let type ← instantiateMVars (← inferType proof)
    if proof.hasMVar || type.hasMVar then continue
    unless ← withReducible <| isDefEq type.appFn!.appFn!.appArg! filter do continue
    let (result, _) ← Meta.simp type ctx
    if bounds.any (·.type == result.expr) then continue
    let proof ← result.mkEqMP proof
    bounds := bounds.push ⟨proof, result.expr, result.expr.appFn!.appArg!, result.expr.appArg!⟩
  return bounds

private def body (f x : Expr) : Expr :=
  (mkApp f x).headBeta.consumeMData

/-- Estimate a split for a product against a power. The split only selects a
rule. Both factors must still satisfy their respective growth bounds. -/
private partial def degree (bounds : Array Bound) (x base e : Expr) : MetaM Nat := do
  let e := e.consumeMData.headBeta.consumeMData
  unless e.containsFVar x.fvarId! do return 0
  let fn ← mkLambdaFVars #[x] e
  for h in bounds do
    if ← withReducible <| isDefEq h.lhs fn then
      let b := body h.rhs x
      if b.isAppOf ``HPow.hPow then
        if ← withReducible <| isDefEq b.appFn!.appArg! base then
          if let some k ← getNatValue? b.appArg! then return k
  let deg := degree bounds x base
  if e.isAppOf ``HPow.hPow then
    if let some n ← getNatValue? e.appArg! then
      return (← deg e.appFn!.appArg!) * n
  if e.isAppOf ``HMul.hMul then
    return (← deg e.appFn!.appArg!) + (← deg e.appArg!)
  if e.isAppOf ``HAdd.hAdd || e.isAppOf ``Max.max then
    return max (← deg e.appFn!.appArg!) (← deg e.appArg!)
  return 1

private def natPower (x e : Expr) : MetaM Bool := do
  unless e.isAppOfArity ``HPow.hPow 6 && !e.appArg!.containsFVar x.fvarId! do return false
  withReducible <| isDefEq (← inferType e.appArg!) (mkConst ``Nat)

private structure Config where
  simpCtx : Simp.Context
  bounds : Array Bound
  extra : Name → Option Name

/-- Roll back a speculative comparison unless it closes all its subgoals. -/
private def closes (action : TacticM (List MVarId)) : TacticM Bool :=
  Tactic.tryCatchRestore
    (do
      unless (← action).isEmpty do failure
      return true)
    (fun _ => pure false)

/-- Only structural steps can expose new leaves. Projections on the right,
changes of target and alternative factor orders are tried as complete proofs.
Each transitivity step consumes a certificate along that search path. -/
private partial def compareGrowth (cfg : Config) (goal : MVarId) (strict : Bool)
    (normalize := false) : TacticM (List MVarId) := do
  let some goal ← (if normalize then Prod.fst <$> simpTarget goal cfg.simpCtx
                    else pure (some goal)) | return []
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``IsBigO do
    setGoals [goal]
    evalTactic (← `(tactic| first | assumption | positivity | (intro; positivity) | decide))
    return ← getUnsolvedGoals
  if target.hasMVar then failure
  let lhs := target.appFn!.appArg!
  let rhs := target.appArg!
  for b in cfg.bounds do
    if ← withReducible <| isDefEq b.type target then
      goal.assign b.proof
      return []
  if ← withReducible <| isDefEq lhs rhs then
    return ← goal.applyConst ``isBigO_refl
  let run := fun (gs : List MVarId) (complete : Bool) (simp : Bool) => do
    let mut leaves := []
    for g in gs do
      leaves := leaves ++ (← compareGrowth cfg g complete simp)
    return leaves
  let step := fun name => do run (← goal.applyConst name) strict false
  let prove := fun name => closes (do run (← goal.applyConst name) true false)
  let domain ← whnf (← inferType lhs)
  withLocalDeclD `x domain.bindingDomain! fun x => do
    let a := body lhs x
    let b := body rhs x
    let fixed := fun (e : Expr) => !e.containsFVar x.fvarId!
    let number := (← getOfNatValue? a ``Real).map Prod.fst
    if number == some 0 then return ← step ``isBigO_zero
    if number == some 1 then
      if b.isAppOf ``Nat.cast && b.appArg! == x then
        if ← prove ``one_nat then return []
      if b == x then
        if ← prove ``one_real then return []
      if fixed b then
        if ← prove ``isBigO_const_const then return []
    -- A supplied bound can connect the current comparison at either end.
    for i in [:cfg.bounds.size] do
      let h := cfg.bounds[i]!
      let rule ← if ← withReducible <| isDefEq lhs h.lhs then pure (some ``from_bound)
        else if ← withReducible <| isDefEq rhs h.rhs then pure (some ``to_bound)
        else pure none
      if let some rule := rule then
        if ← closes (do
            let [g] ← goal.apply (← mkAppM rule #[h.proof]) | failure
            compareGrowth { cfg with bounds := cfg.bounds.eraseIdx! i } g true) then
          return []
    if fixed a && number != some 1 then return ← step ``constant
    if a.isAppOf ``HAdd.hAdd then return ← step ``IsBigO.add
    if a.isAppOf ``Max.max then return ← step ``maximum
    if a.isAppOf ``Nat.cast || a.isAppOf ``NatCast.natCast then
      if let some name := cfg.extra (a.appArg!.getAppFn.constName?.getD .anonymous) then
        return ← run (← goal.applyConst name) strict true
    let mul := a.isAppOf ``HMul.hMul
    if mul && fixed a.appFn!.appArg! then return ← step ``IsBigO.const_mul_left
    if mul && fixed a.appArg! then return ← step ``mul_const
    if b.isAppOf ``HAdd.hAdd then
      if ← prove ``add_left <||> prove ``add_right then return []
    if b.isAppOf ``Max.max then
      if ← prove ``max_left <||> prove ``max_right then return []
    if b.isAppOf ``HMul.hMul then
      if mul then
        if ← prove ``IsBigO.mul <||> prove ``mul_swap then return []
      if ← prove ``mul_left <||> prove ``mul_right then return []
      if mul && !strict then return ← step ``IsBigO.mul
    if ← natPower x b then
      if number == some 1 then return ← step ``one_pow_right
      if ← natPower x a then
        if ← withReducible <| isDefEq a.appArg! b.appArg! then
          return ← step ``IsBigO.pow
        if ← prove ``pow_le then return []
      if mul then
        if let some n ← getNatValue? b.appArg! then
          if n ≥ 2 then
            let d ← degree cfg.bounds x b.appFn!.appArg! a.appFn!.appArg!
            let i := min (n - 1) (max 1 d)
            let rule := mkApp2 (← mkConstWithFreshMVarLevels ``mul_pow) (mkNatLit i)
              (mkNatLit (n - i))
            return ← run (← goal.apply rule) strict true
      if ← prove ``to_pow then return []
    if strict then failure
    return [goal]

/-- Run `growth_bound` with additional rules indexed by the head symbol of a
cast natural expression. Each rule should reduce it to smaller Big-O goals. -/
def evalGrowthBound (terms : Array (TSyntax `term))
    (extra : Name → Option Name := fun _ => none) : TacticM Unit := focus do
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOf ``IsBigO do throwError "expected an IsBigO goal"
    let ctx ← normalization
    let bounds ← collect ctx terms target.appFn!.appFn!.appArg!
    setGoals (← compareGrowth ⟨ctx, bounds, extra⟩ goal false true)

/-- Compose local and optional supplied Big-O bounds on real-valued functions.
Natural casts, addition, maximum, products and natural powers are supported.
Missing comparisons remain goals. -/
syntax "growth_bound" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| growth_bound) => evalGrowthBound #[]
  | `(tactic| growth_bound [$terms:term,*]) => evalGrowthBound terms.getElems

end Asymptotics.Growth
