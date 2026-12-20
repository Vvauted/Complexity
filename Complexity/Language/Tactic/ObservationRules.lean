/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Representation
import Complexity.Language.Tactic.Observations
import Lean.Elab.Tactic.Simp

/-!
# Project selected observations through a known representation

Use `expose_observations [input] simp [rules]` to work with the
consequences of a representation without changing the input proof.
Only the selected facts are simplified and only the listed rules are
added to `simp only`. A remaining conjunction is projected recursively.
With `+scalars` also open product and embedding representations and
present natural equalities to arithmetic in the vocabulary of the
selected range assumptions.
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

/-- Use only operands of the selected numerical comparisons. Stop at
an application outside ordinary arithmetic, in particular at the named
fields of a model. Do not traverse its representation or implementation. -/
private partial def operands (e : Lean.Expr) : Array Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``OfNat.ofNat || e.isRawNatLit then #[]
  else if e.isAppOfArity ``Nat.succ 1 then operands e.appArg!
  else if [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``Nat.add, ``Nat.mul, ``Nat.sub].any
      (fun op => e.isAppOf op) && e.getAppNumArgs ≥ 2 then
    operands e.appFn!.appArg! ++ operands e.appArg!
  else #[e]

private def namesFrom (fields : Array (Lean.Expr × Lean.Expr)) : MetaM (Array Lean.Expr) := do
  let mut names := #[]
  for (_, prop) in fields do
    let prop := prop.consumeMData
    unless prop.isAppOfArity ``LE.le 4 || prop.isAppOfArity ``LT.lt 4 do continue
    unless prop.getAppArgs[0]!.isConstOf ``Nat do continue
    for x in operands prop.appFn!.appArg! ++ operands prop.appArg! do
      if x.hasMVar || x.hasLooseBVars || names.contains x then continue
      if (← inferType x).isConstOf ``Nat then names := names.push x
  return names

/-- Keep the actual encoding. A projection through an embedding can
take a mathematical name only if the two terms are definitionally equal. -/
private def scalarType (names : Array Lean.Expr) (prop : Lean.Expr) : MetaM Lean.Expr := do
  let some (α, a, b) := prop.eq? | return prop
  if prop.hasMVar then return prop
  withNewMCtxDepth do
    unless ← isDefEq α (mkConst ``Nat) do return prop
    let named := fun x => do
      for y in names do
        if ← isDefEq x y then return y
      return x
    let out := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) (← named a) (← named b)
    return if ← isDefEq prop out then out else prop

private def project (hints rules : Array (TSyntax `term)) (scalars := false) : TacticM Unit :=
    withoutRecover <| focus <| withMainContext do
  let rules ← if scalars then do
      pure (rules ++ #[← `(Representation.prod_rel), ← `(Representation.comap_rel),
        ← `(Representation.nat), ← `(Representation.ofEmbedding_rel)])
    else pure rules
  let lemmas ← rules.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  let stx ← `(tactic| simp (config := { failIfUnchanged := false }) only [$lemmas,*])
  let ctx ← mkSimpContext stx false
  let mut seen : Std.HashSet Lean.Expr := {}
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      seen := seen.insert (← instantiateMVars decl.type).consumeMData
  let facts ← hints.mapM fun hint => selectFacts hint
  let mut fields := #[]
  for fact in facts.flatten do
    let type ← instantiateMVars (← inferType fact)
    let (result, _) ← Meta.simp type ctx.ctx ctx.simprocs
    let proof ← result.mkEqMP fact
    fields := fields ++ (← conjuncts proof result.expr)
  let names ← if scalars then namesFrom fields else pure #[]
  let mut goal ← getMainGoal
  for (field, prop) in fields do
    let prop := prop.consumeMData
    let prop ← if scalars then scalarType names prop else pure prop
    if prop.isConstOf ``True || seen.contains prop then continue
    let (_, next) ← goal.note (← mkFreshUserName `observation) field (some prop)
    goal := next
    seen := seen.insert prop
  replaceMainGoal [goal]

/-- Expose conjunction leaves in selected proofs or immediate proof
fields of records. Optional rules characterize known input shapes.
The original observations, other hypotheses and goal are unchanged. -/
syntax "expose_observations " "[" term,+ "]" (" simp " "[" term,+ "]")? : tactic

/-- Also project product, comap and embedding relations. State scalar
equalities at `Nat`, preferring definitionally equal operands of the
selected inequalities. No inequality, encoding or heap is inferred. -/
syntax "expose_observations" " +scalars" " [" term,+ "]" (" simp " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| expose_observations [$hints,*] $[simp [$rules,*]]?) =>
    project hints.getElems (rules.map (·.getElems) |>.getD #[])
  | `(tactic| expose_observations +scalars [$hints,*] $[simp [$rules,*]]?) =>
    project hints.getElems (rules.map (·.getElems) |>.getD #[]) true

end Complexity.Language.Observations
