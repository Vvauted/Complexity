/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.CertifiedFold

/-!
# Share a user-supplied induction principle

`certified_fold% via principle returning C by ...` accepts a unary
induction rule, including one strengthened with transitions. The proof
block has one goal per case of the rule. The induction hypotheses there
are certificates alone. The generated induction principle provides the
original induction hypotheses in their original positions, followed
by the child certificates in order and the parent certificate.
-/

namespace Complexity.Language.CertifiedFold

open Lean Meta Elab

/-- Check source steps before introducing any observation predicate. -/
private def proveSteps (principle cert : Expr) (labels : Array Name)
    (steps : TSyntax `Lean.Parser.Tactic.tacticSeq) : TermElabM (Array Expr) := do
  let mut proofs := #[]
  let mut goals := #[]
  let mut type ← inferType (mkApp principle cert)
  for label in labels do
    let .forallE _ minor rest _ := type.consumeMData
      | throwError "expected an independent case '{label}'"
    if rest.hasLooseBVar 0 then throwError "a later case depends on '{label}'"
    let root ← mkFreshExprSyntheticOpaqueMVar minor
    let (_, g) ← root.mvarId!.intros
    g.setTag label
    goals := goals.push g
    proofs := proofs.push root
    type := rest
  let some first := goals[0]? | throwError "expected at least one source case"
  let pending ← Tactic.run first <| Tactic.withoutRecover do
    Tactic.setGoals goals.toList
    Tactic.evalTactic steps
    Term.synthesizeSyntheticMVarsNoPostponing
  if let g :: _ := pending then
    g.withContext do throwError "unfinished source step{indentExpr (← g.getType)}"
  let completed ← proofs.mapM instantiateMVars
  if completed.any fun p => p.hasExprMVar || p.hasSorry then
    throwError "expected complete source steps"
  return completed

/-- Adapter from an observation handler to the corresponding paired step.
The same position in the original rule identifies each recursive hypothesis. -/
private def observeCase (motive cert observe handler source : Expr) :
    MetaM (Name × Expr × Expr) := do
  let label ← handler.fvarId!.getUserName
  let orig ← inferType handler
  let both ← forallBoundedTelescope (← inferType motive) (some 1) fun xs _ => do
    mkLambdaFVars xs (← mkAppM ``And #[mkApp cert xs[0]!, mkApp observe xs[0]!])
  let paired := orig.replaceFVar motive both
  forallTelescope orig fun xs out => do
    unless out.consumeMData.isApp && out.consumeMData.appFn! == motive do
      throwError "expected '{label}' to conclude in the motive"
    let target := out.consumeMData.appArg!
    let flags ← xs.mapM fun x => do
      let t := (← inferType x).consumeMData
      if t.isApp && t.appFn! == motive then return true
      if t.containsFVar motive.fvarId! then throwError "expected a direct hypothesis in '{label}'"
      return false
    forallBoundedTelescope paired (some xs.size) fun args _ => do
      let parent := (target.replaceFVars xs args)
      let mut plain := #[]
      let mut observed := #[]
      let mut certificates := #[]
      for x in args, ih in flags do
        if ih then
          let child ← mkAppM ``And.left #[x]
          plain := plain.push child
          certificates := certificates.push child
          observed := observed.push (← mkAppM ``And.right #[x])
        else
          plain := plain.push x
          observed := observed.push x
      let result := mkAppN source plain
      let mut target ← mkArrow (mkApp cert parent) (mkApp observe parent)
      for child in certificates.reverse do target ← mkArrow (← inferType child) target
      let observer ← caseTelescope args (← observed.mapM inferType) target
      let adapter ← withLocalDeclD label observer fun h => do
        let observedParent := mkApp (mkAppN h (observed ++ certificates)) result
        let pair ← mkAppM ``And.intro #[result, observedParent]
        mkLambdaFVars (#[h] ++ args) pair
      return (label, observer, adapter)

private def generateUnary (rule cert : Expr)
    (steps : TSyntax `Lean.Parser.Tactic.tacticSeq) : TermElabM Expr := do
  let labels ← forallTelescope (← inferType rule) fun xs conclusion => do
    unless xs.size ≥ 3 && conclusion.consumeMData == mkApp xs[0]! xs.back! do
      throwError "expected a unary induction rule with named cases"
    (xs.extract 1 (xs.size - 1)).mapM fun h => h.fvarId!.getUserName
  let sources ← proveSteps rule cert labels steps
  forallTelescope (← inferType rule) fun xs _ => do
    let motive := xs[0]!
    let handlers := xs.extract 1 (xs.size - 1)
    let input := xs.back!
    withLocalDeclD `motive (← inferType motive) fun obs => do
      let mut cases := #[]
      for h in handlers, source in sources do
        cases := cases.push (← observeCase motive cert obs h source)
      let names := cases.map fun c => (c.1, BinderInfo.default, fun _ => pure c.2.1)
      withLocalDecls names fun args => do
        let both ← mkLambdaFVars #[input] (← mkAppM ``And #[mkApp cert input, mkApp obs input])
        let minors := cases.zipWith (fun c h => (mkApp c.2.2 h).headBeta) args
        let pair := mkApp (mkAppN (mkApp rule both) minors) input
        let term ← mkLambdaFVars (#[obs] ++ args ++ #[input]) (← mkAppM ``And.right #[pair])
        if term.containsFVar motive.fvarId! then throwError "dependent rule parameters"
        return term

syntax "certified_fold% " &"via" term:max " returning " term:max
  " by " Lean.Parser.Tactic.tacticSeq : term

elab_rules : term
  | `(certified_fold% via $rule returning $cert by $steps:tacticSeq) =>
    Term.withoutErrToSorry do
      let elim ← Term.elabTerm rule none
      Term.synthesizeSyntheticMVarsNoPostponing
      let elim ← instantiateMVars elim
      let type ← inferType elim
      unless type.isForall do throwErrorAt rule "expected an induction rule"
      let predicate ← Term.elabTermEnsuringType cert type.bindingDomain!
      Term.synthesizeSyntheticMVarsNoPostponing
      generateUnary elim (← instantiateMVars predicate) steps

end Complexity.Language.CertifiedFold
