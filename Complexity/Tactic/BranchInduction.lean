/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Lean

/-!
# Reusing a case analysis

A branch proof is an ordinary elimination principle. Introduce an arbitrary
motive and use Lean's own induction and case tactics to expose the branches.
Each named leaf becomes an explicit premise quantified over its local
variables and justified hypotheses. Applications may choose different
motives and hence different additional assumptions.
-/

namespace Complexity.BranchInduction

open Lean Meta Elab Tactic

private def scopeKey := `Complexity.BranchInduction.active

/-- Select a predicate application as a premise of the enclosing principle.
An arithmetic side condition, for example descent, cannot become a case. -/
elab "branch_case " label:ident : tactic => withMainContext do
  let g ← getMainGoal
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  unless goal.isApp && goal.appFn!.isFVar do
    throwError "expected the induction motive at one input"
  let motive := goal.appFn!.fvarId!
  unless (← getOptions).get scopeKey Name.anonymous == motive.name do
    throwError "branch_case needs the motive of the enclosing branch_induction"
  let ids := (← getLCtx).getFVarIds
  let args := ids.extract (ids.idxOf motive + 1) ids.size
  let (_, handler) ← g.revert args true
  let label := label.getId.eraseMacroScopes
  unless label.isAtomic do throwError "a branch name must be a single identifier"
  handler.setTag (motive.name ++ handler.name ++ label)
  replaceMainGoal []

/-- Instantiating under a temporary assignment resolves delayed substitutions
introduced by splitting and reverting. Only named handlers at the original
motive are abstracted. No assignment survives the enclosing state snapshot. -/
private def abstractHandlers (proof motive : Expr) (handlers : List MVarId)
    (seen : NameSet := {}) : MetaM Expr := do
  match handlers with
  | [] => instantiateMVars proof
  | id :: rest =>
    let tag ← id.getTag
    let type ← instantiateMVars (← id.getType)
    unless tag.getPrefix == motive.fvarId!.name ++ id.name do
      id.withContext do
        throwError "unresolved proof obligation in branch analysis{indentExpr type}"
    let label := Name.mkSimple tag.getString!
    if seen.contains label then throwError "duplicate branch '{label}'"
    if type.hasExprMVar then throwError "the type of case '{label}' is not determined"
    forallTelescopeReducing type fun _ result => do
      let result := result.consumeMData
      unless result.isApp && result.appFn! == motive do
        throwError "case '{label}' does not establish the original motive"
    withLocalDeclD label type fun h => do
      id.assign h
      let body ← abstractHandlers proof motive rest (seen.insert label)
      mkLambdaFVars #[h] body

/-- Build a term of type `∀ motive, branch₁ → … → ∀ i, motive i`.
Use ordinary induction or case tactics, then mark the leaves with
`branch_case`. Each label names a case for `induction … using`. A
handler retains all branch-local hypotheses. Clear any irrelevant
ones before marking its leaf. Prefer a definition's `.induct_unfolding`
when it already provides the necessary split and result index. -/
syntax "branch_induction " "(" ident " : " term ")" " => " Lean.Parser.Tactic.tacticSeq : term

elab_rules : term
  | `(branch_induction ($i:ident : $ty:term) => $steps:tacticSeq) =>
    Term.withoutErrToSorry do
      let dom ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let dom ← instantiateMVars dom
      let motiveTy ← mkArrow dom (mkSort .zero)
      withLocalDeclD `motive motiveTy fun motive => do
        let root ← mkFreshExprSyntheticOpaqueMVar
          (mkForall i.getId .default dom (mkApp motive (mkBVar 0)))
        let (_, first) ← root.mvarId!.intro i.getId
        let remaining ← withOptions (fun opts => opts.set scopeKey motive.fvarId!.name) do
          Tactic.run first <| withoutRecover do
            evalTactic steps
            Term.synthesizeSyntheticMVarsNoPostponing
        if let first :: _ := remaining then
          first.withContext do
            throwError "unfinished branch analysis, close side conditions and mark each leaf with branch_case{indentExpr (← first.getType)}"
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars root
        let pending ← getMVarsNoDelayed proof
        if pending.isEmpty then throwError "expected at least one branch_case"
        let result ← withoutModifyingState <| abstractHandlers proof motive pending.toList
        let term ← mkLambdaFVars #[motive] result
        let type ← inferType term
        for e in #[term, type] do
          if e.hasExprMVar || e.hasSorry || e.hasLooseBVars then
            throwError "the induction principle contains an incomplete proof"
        return term

end Complexity.BranchInduction
