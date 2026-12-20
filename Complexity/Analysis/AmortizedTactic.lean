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

With a proved local inequality, `amortized_bound using costs with localBound`
transfers either a single cost or a family. For a prefix of an indexed
family append `through hm` with `hm : m ≤ n`.
-/

namespace Complexity.AmortizedBound

open Lean Meta Elab Tactic

initialize registerTraceClass `Complexity.amortized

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
      evalTactic (← `(tactic| first | exact le_rfl | (apply le_of_eq; simp only [Nat.cast_id, Nat.cast_zero, Nat.cast_one] <;> ring) | (apply le_of_eq; ring)))) do
    throwError "the total must include the initial potential and all fixed charges{indentExpr (← endpoint.getType)}"
  setGoals [localBound]

/-- Transfer a verified step bound with a uniform per-operation charge. -/
elab "amortized_bound" " using " cost:term:max &"potential" phi:term:max
    &"charge" q:term:max : tactic => transfer cost phi q true

/-- Transfer a verified step bound with a varying per-operation charge. -/
elab "amortized_bound" " using " cost:term:max &"potential" phi:term:max
    &"charges" qs:term:max : tactic => transfer cost phi qs false

/-- Convert the difference form only via the ordered group law.
Use the additive form for natural credit. This interface does not
apply an ordered group rewrite to truncated subtraction. -/
private def additive (proof : Expr) : TermElabM Expr := do
  let_expr LE.le _ _ lhs _ := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
    | throwError "expected a local potential inequality"
  unless lhs.isAppOf ``HSub.hSub || lhs.isAppOf ``Sub.sub do return proof
  let h ← Term.exprToSyntax proof
  Term.withoutErrToSorry do
    let p ← Term.elabTerm (← `(sub_le_iff_le_add.mp $h)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p

/-- Read the two endpoints of the *proved* local inequality. The
transfer theorem checks its unit and both the fixed allowances. -/
private def step (cost credit : Expr) : TermElabM Expr := do
  let_expr LE.le ty _ steps price := (← instantiateMVars (← inferType cost)).consumeMData.headBeta.consumeMData
    | throwError "expected one measured cost inequality"
  unless ← withReducible (isDefEq ty (mkConst ``Nat)) do
    throwError "expected a natural step count"
  let trailing := separate price ``HAdd.hAdd ``Nat.add
  let (product, b) := trailing.getD (price, mkNatLit 0)
  let some (k, work) := separate product ``HMul.hMul ``Nat.mul
    | throwError "expected a cost of the form K * (units + c) + b"
  trace[Complexity.amortized] "converting the local credit inequality"
  let h ← additive credit
  let_expr LE.le α _ lhs rhs := (← instantiateMVars (← inferType h)).consumeMData.headBeta.consumeMData
    | throwError "expected an additive potential inequality"
  let some (_, after) := separate lhs ``HAdd.hAdd ``Nat.add
    | throwError "expected units plus outgoing potential"
  let some (charge, before) := separate rhs ``HAdd.hAdd ``Nat.add
    | throwError "expected an amortized charge plus incoming potential"
  trace[Complexity.amortized] "matching measured and amortized units"
  let transferAt := fun units c => do
    -- A large scale may itself be the price of a compiled program.
    -- Matching K * n against K * n + 0 by unfolding both sides can
    -- force that whole computation. Choose the literal premise shape.
    if trailing.isNone then
      return ← mkAppOptM ``Finset.transfer_step_mul_le
        #[some α, none, none, none, none, some steps, some units, some k, some c,
          some before, some after, some charge, some cost, some h]
    mkAppOptM ``Finset.transfer_step_le
      #[some α, none, none, none, none, some steps, some units, some k, some c, some b,
        some before, some after, some charge, some cost, some h]
  -- A trailing summand can be part of the algorithmic units. Let
  -- the local lemma settle the boundary, never the proposed budget.
  if let some (units, fixed) := separate work ``HAdd.hAdd ``Nat.add then
    if let some proof ← observing? (transferAt units fixed) then return proof
  trace[Complexity.amortized] "trying the full work expression as the unit"
  transferAt work (mkNatLit 0)

/-- Project an indexed family from an already scaled inequality. The
old potential is the only template. The adjacent occurrence is checked
against it before telescoping. -/
private def series (cost credit : Expr) (bound : Option Expr) : TermElabM Expr := do
  let ty ← instantiateMVars (← inferType cost)
  forallBoundedTelescope ty (some 2) fun args _ => do
    let #[i, hi] := args | throwError "expected an index and a range proof"
    let_expr LT.lt α _ idx n := ← inferType hi
      | throwError "expected an index bound i < n"
    unless α.isConstOf ``Nat && idx == i && !n.containsFVar i.fvarId! do
      throwError "expected a fixed natural length"
    let m ← match bound with
      | none => pure n
      | some hm => do
        let_expr LE.le β _ m top := ← inferType hm
          | throwError "expected a prefix bound m ≤ n"
        unless β.isConstOf ``Nat && (← isDefEq top n) do
          throwError "the prefix bound must refer to the recorded length {n}"
        pure m
    withLocalDeclD `inPrefix (← mkLT i m) fun hin => do
      let h ← match bound with
        | none => pure hin
        | some hm => mkAppM ``Nat.lt_of_lt_of_le #[hin, hm]
      let localCredit := mkApp2 credit i h
      try check localCredit
      catch _ => throwError "the local inequality must apply at each measured index"
      let paid ← step (mkApp2 cost i h) localCredit
      trace[Complexity.amortized] "checking adjacency of the credit family"
      let_expr LE.le field _ lhs rhs := ← inferType paid | failure
      let some (steps, after) := separate lhs ``HAdd.hAdd ``Nat.add | failure
      let some (charge, before) := separate rhs ``HAdd.hAdd ``Nat.add | failure
      for e in #[steps, charge, before] do
        if e.containsFVar hin.fvarId! then
          throwError "express steps, charge and potential as functions of the index"
      let potential ← mkLambdaFVars #[i] before
      let expected := mkApp potential (← mkAppM ``Nat.succ #[i])
      unless ← isDefEq expected after do
        throwError "the outgoing credit does not match the next incoming credit{indentExpr after}\nexpected{indentExpr expected}"
      mkAppOptM ``Finset.sum_range_add_potential_le
        #[some field, none, none, none, some (← mkLambdaFVars #[i] steps),
          some (← mkLambdaFVars #[i] charge), some potential, some m,
          some (← mkLambdaFVars #[i, hin] paid)]

private def align : TacticM Unit := withMainContext do
  trace[Complexity.amortized] "checking the arithmetic of an endpoint"
  evalTactic (← `(tactic|
    first
    | (with_reducible exact le_rfl)
    | (apply le_of_eq
       simp only [Nat.cast_id, Nat.cast_sum, Nat.cast_zero, Nat.cast_one,
         Nat.cast_add, Nat.cast_mul, add_zero, mul_zero, zero_add, add_assoc,
         one_add_one_eq_two, Finset.sum_add_distrib, ← Finset.mul_sum,
         Finset.sum_const, Finset.card_range, nsmul_eq_mul]
       <;> ring)
    | (apply le_of_eq; ring)))

private def combine (cost credit : TSyntax `term) (bound : Option (TSyntax `term)) :
    TacticM Unit := withoutRecover <| focus <| withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if goal.hasExprMVar then throwError "specify the budget before applying amortized_bound"
  let get := fun t => do
    let p ← instantiateMVars (← elabTerm t none)
    if p.hasMVar then throwErrorAt t "supply all parameters of this proof"
    pure p
  trace[Complexity.amortized] "reading the cost and potential lemmas"
  let costs ← get cost
  let credits ← get credit
  let hm ← bound.mapM get
  trace[Complexity.amortized] "transferring local inequalities"
  let proof ← if (← instantiateMVars (← inferType costs)).isForall then
      series costs credits hm
    else do
      if hm.isSome then throwError "a prefix needs an indexed cost family"
      step costs credits
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "unresolved parameters in the transferred bound"
  trace[Complexity.amortized] "checking the two endpoints against the measured inequality"
  let measured ← Term.exprToSyntax proof
  unless ← tryTactic (focusAndDone do
      evalTactic (← `(tactic| refine le_trans (le_trans ?_ $measured) ?_))
      trace[Complexity.amortized] "endpoint obligations generated"
      allGoals align) do
    throwError "the requested endpoints or charges differ from the transferred inequality{indentExpr (← inferType proof)}"

/-- Transfer one operation or telescope a proved indexed family.
Supply `through hm` for a prefix whose length is certified by `hm`. -/
syntax "amortized_bound" " using " term:max " with " term:max (&"through" term:max)? : tactic

elab_rules : tactic
  | `(tactic| amortized_bound using $cost with $credit $[through $hm]?) =>
    combine cost credit hm

end Complexity.AmortizedBound
