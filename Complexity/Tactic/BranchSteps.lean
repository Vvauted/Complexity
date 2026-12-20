/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Tactic.BranchInduction

/-!
# Give recursive cases their certified transitions

`branch_steps% principle using [rules] deriving [projections]` produces
a unary induction principle with the same case names. For each direct
recursive hypothesis its case also receives a proved transition
between the parent and that child, followed by the selected consequences.
A client may use a different motive for each proof.
-/

namespace Complexity.BranchSteps

open Lean Meta Elab

/-- Look only at the indices of the relation. Evidence for a sibling
or for the enclosing case alone does not identify this transition. -/
private def tryAt (rule parent child : Expr) (i j : Nat) : MetaM (Option Expr) :=
    withoutModifyingState do
  let (xs, _, rel) ← forallMetaTelescope (← inferType rule)
  let args := rel.getAppArgs
  let some outer := args[i]? | return none
  let some inner := args[j]? | return none
  unless ← withReducible (isDefEq outer parent <&&> isDefEq inner child) do return none
  for x in xs do
    if ← x.mvarId!.isAssigned then continue
    let goal ← instantiateMVars (← inferType x)
    if goal.hasExprMVar || !(← isProp goal) then return none
    unless (← observing? x.mvarId!.assumption).isSome do return none
  let proof ← instantiateMVars (mkAppN rule xs)
  if proof.hasMVar then return none
  return some proof

private def transition (rules : Array Expr) (parent child : Expr) : MetaM Expr := do
  let mut selected : Option Expr := none
  for rule in rules do
    let args := (← inferType rule).getForallBody.getAppArgs
    for i in [:args.size] do
      for j in [:args.size] do
        if i == j then continue
        let some proof ← tryAt rule parent child i j | continue
        if let some prev := selected then
          unless ← withReducible (isDefEq (← inferType prev) (← inferType proof)) do
            throwError "several transitions apply between{indentExpr parent}\nand{indentExpr child}"
        selected := some proof
  let some proof := selected
    | throwError "no supplied transition relates{indentExpr parent}\nto this recursive child with the local guards{indentExpr child}"
  return proof

private structure Handler where
  name : Name
  type : Expr
  recover : Expr

/-- The adapter applies a new handler to the original arguments followed
by facts proved in that very branch. Nothing is required of the motive. -/
private def adapt (rules : Array Expr) (derived : Array Name)
    (motive handler : Expr) : MetaM Handler := do
  let name ← handler.fvarId!.getUserName
  forallTelescope (← inferType handler) fun xs result => do
    let result := result.consumeMData
    unless result.isApp && result.appFn! == motive do
      throwError "case '{name}' does not conclude with the unary motive"
    let parent := result.appArg!
    let mut facts := #[]
    for x in xs do
      let arg := (← inferType x).consumeMData
      unless arg.isApp && arg.appFn! == motive do continue
      let step ← transition rules parent arg.appArg!
      facts := facts.push step
      for projection in derived do
        let h ← mkAppM projection #[step]
        let type ← instantiateMVars (← inferType h)
        if type.hasMVar || !(← isProp type) then
          throwError "'{projection}' must give a determined proposition"
        facts := facts.push h
    let mut type := result
    for h in facts.reverse do type ← mkArrow (← inferType h) type
    type ← mkForallFVars xs type
    let recover ← withLocalDeclD name type fun next => do
      let body ← mkLambdaFVars xs (mkAppN next (xs ++ facts))
      mkLambdaFVars #[next] body
    return ⟨name, type, recover⟩

private def abstractCases (principle motive input : Expr) (cases : List Handler)
    (actual formal : Array Expr := #[]) : MetaM Expr := do
  match cases with
  | [] =>
    let term := mkAppN principle (#[motive] ++ actual ++ #[input])
    mkLambdaFVars (#[motive] ++ formal ++ #[input]) term
  | c :: cs =>
    withLocalDeclD c.name c.type fun handler =>
      abstractCases principle motive input cs
        (actual.push (mkApp c.recover handler).headBeta) (formal.push handler)

private def extend (principle : Expr) (rules : Array Expr) (derived : Array Name) :
    MetaM Expr := withNewMCtxDepth do
  forallTelescope (← inferType principle) fun xs conclusion => do
    unless xs.size ≥ 3 do throwError "expected a unary induction principle with named cases"
    let motive := xs[0]!
    let input := xs.back!
    unless ← isDefEq conclusion (mkApp motive input) do
      throwError "expected the conclusion of a unary induction principle"
    let handlers ← (xs.extract 1 (xs.size - 1)).mapM (adapt rules derived motive)
    abstractCases principle motive input handlers.toList

/-- Attach one relation and optional projections to each recursive edge.
The two indices must occur as separate arguments of the relation. -/
syntax "branch_steps% " term:max " using " "[" term,+ "]"
  (&"deriving" "[" ident,+ "]")? : term

elab_rules : term
  | `(branch_steps% $principle using [$rules,*] $[deriving [$projections,*]]?) =>
    Term.withoutErrToSorry do
      let elim ← Term.elabTerm principle none
      let rules ← rules.getElems.mapM fun h => Term.elabTerm h none
      Term.synthesizeSyntheticMVarsNoPostponing
      let elim ← instantiateMVars elim
      let rules ← rules.mapM instantiateMVars
      if elim.hasMVar || rules.any (·.hasMVar) then
        throwError "apply the supplied principle and transition families to their fixed parameters"
      let ids := projections.map (·.getElems) |>.getD #[]
      let derived ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
      extend elim rules derived

end Complexity.BranchSteps
