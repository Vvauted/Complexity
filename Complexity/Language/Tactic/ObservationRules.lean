/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.Observations
import Lean.Elab.Tactic.Simp

/-!
# Project selected observations through a known representation

Use `expose_observations [input] simp [rules]` to work with the
consequences of a representation without changing the input proof.
Only the selected facts are simplified and only the listed rules are
added to `simp only`. A remaining conjunction is projected recursively.
-/

namespace Complexity.Language.Observations

open Lean Meta Elab Tactic

/-- Retain the spelling of each leaf of a simplified proposition.
Its proof can still have a definitionally equal but unreduced type.
Do not unfold a user relation to look for further fields. -/
partial def conjuncts (proof type : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let head ← withReducible (whnf type)
  let_expr And left right := head | return #[(proof, type)]
  let l := mkApp3 (mkConst ``And.left) left right proof
  let r := mkApp3 (mkConst ``And.right) left right proof
  return (← conjuncts l left) ++ (← conjuncts r right)

private def project (hints rules : Array (TSyntax `term)) : TacticM Unit :=
    withoutRecover <| focus <| withMainContext do
  let lemmas ← rules.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  let stx ← `(tactic| simp (config := { failIfUnchanged := false }) only [$lemmas,*])
  let ctx ← mkSimpContext stx false
  let mut seen : Std.HashSet Lean.Expr := {}
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      seen := seen.insert (← instantiateMVars decl.type).consumeMData
  let facts ← hints.mapM fun hint => selectFacts hint
  let mut goal ← getMainGoal
  for fact in facts.flatten do
    let type ← instantiateMVars (← inferType fact)
    let (result, _) ← Meta.simp type ctx.ctx ctx.simprocs
    let proof ← result.mkEqMP fact
    for (field, prop) in ← conjuncts proof result.expr do
      let prop := prop.consumeMData
      if prop.isConstOf ``True || seen.contains prop then continue
      let (_, next) ← goal.note (← mkFreshUserName `observation) field (some prop)
      goal := next
      seen := seen.insert prop
  replaceMainGoal [goal]

/-- Expose conjunction leaves in selected proofs or immediate proof
fields of records. Optional rules characterize known input shapes.
The original observations, other hypotheses and goal are unchanged. -/
syntax "expose_observations " "[" term,+ "]" (" simp " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| expose_observations [$hints,*] $[simp [$rules,*]]?) =>
    project hints.getElems (rules.map (·.getElems) |>.getD #[])

end Complexity.Language.Observations
