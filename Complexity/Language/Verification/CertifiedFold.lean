/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Lean

/-!
# A shared fold for indexed derivations

`certified_fold% R returning C using [step₁, ..., stepₙ]` takes an
inductive proposition applied to its parameters, an index predicate and
one proof per constructor. In each step the recursive premises are replaced
by the certificates at those child indices. The result accepts an existing
derivation, a second predicate and its handlers. These handlers see the same
inputs as the source steps, plus the observations at the children.

The term specializes the native recursor to the conjunction of the two
predicates. No derivation is reconstructed. In particular the observation
may depend on the indices but is never an assumption of a source step.
Only direct recursive premises of a single inductive family are supported.
-/

namespace Complexity.Language.CertifiedFold

open Lean Meta Elab Term

private structure Case where
  label : Name
  source : Expr
  observer : Expr
  combine : Expr

/-- Preserve binder kinds and order. A new proof cannot stand in for a
derivation appearing in the types of later fields. -/
def caseTelescope (fields types : Array Expr) (result : Expr) : MetaM Expr := do
  let mut t := result
  for i in [:fields.size] do
    let j := fields.size - i - 1
    let f := fields[j]!
    let d ← f.fvarId!.getDecl
    if t.containsFVar f.fvarId! && !(← isDefEq d.type types[j]!) then
      throwError "a later field depends on recursive proof '{d.userName}'"
    t := mkForall d.userName d.binderInfo types[j]! (t.abstract #[f])
  return t

/-- Construct the two public case types and the adapter to a native minor
premise. Recursive fields are paired with their hypotheses in constructor
order. The adapter checks the types before exposing their projections. -/
private def branch (family : Name) (ctor : ConstructorVal) (minor : Expr) : MetaM Case :=
  forallTelescope minor fun xs result => do
    let_expr And src obs := result.headBeta
      | throwError "unexpected recursor result for {ctor.name}"
    let fields := xs.extract 0 ctor.numFields
    let children := xs.extract ctor.numFields xs.size
    let mut types := #[]
    let mut values := #[]
    let mut extra := #[]
    for x in fields do
      let ty := (← inferType x).consumeMData
      if ty.isAppOf family then
        let some ih := children[extra.size]?
          | throwError "missing induction hypothesis for {ctor.name}"
        let both ← whnfUntil (← inferType ih) ``And
        let some both := both | throwError "expected a direct recursive premise of {ctor.name}"
        let_expr And proofType _ := both | failure
        types := types.push proofType
        values := values.push (← mkAppM ``And.left #[ih])
        extra := extra.push (← mkAppM ``And.right #[ih])
      else
        types := types.push ty
        values := values.push x
    if extra.size != children.size then
      throwError "only direct recursive premises are supported in {ctor.name}"
    let source ← caseTelescope fields types src
    let mut observer := obs
    for h in extra.reverse do observer ← mkArrow (← inferType h) observer
    observer ← caseTelescope fields types observer
    let combine ← withLocalDeclD `step source fun left =>
      withLocalDeclD `observe observer fun right => do
        let pair ← mkAppM ``And.intro #[mkAppN left values, mkAppN right (values ++ extra)]
        mkLambdaFVars #[left, right] (← mkLambdaFVars xs pair)
    return ⟨ctor.name, source, observer, combine⟩

private def recursor (r : Expr) (info : InductiveVal) : MetaM Expr := do
  let name := mkRecName info.name
  let recInfo ← getConstInfo name
  let us := r.getAppFn.constLevels!
  let levels := if recInfo.levelParams.length == us.length then us else .zero :: us
  return mkAppN (mkConst name levels) r.getAppArgs

private def generate (relation certificate : Expr) (info : InductiveVal)
    (steps : Array (TSyntax `term)) : TermElabM Expr := do
  let domain ← inferType relation
  withLocalDeclD `observe domain fun observe => do
    let motive ← forallTelescope domain fun ix _ => do
      withLocalDeclD `run (mkAppN relation ix) fun run => do
        let both ← mkAppM ``And #[(mkAppN certificate ix).headBeta, mkAppN observe ix]
        mkLambdaFVars (ix.push run) both
    let recFn := mkApp (← recursor relation info) motive
    let cases ← forallBoundedTelescope (← inferType recFn) (some steps.size) fun minors _ => do
      let mut cases := #[]
      for minor in minors, name in info.ctors do
        let ctor ← getConstInfoCtor name
        cases := cases.push (← branch info.name ctor (← inferType minor))
      return cases
    let mut prepared := #[]
    for c in cases, step in steps do
      let proof ← withRef step do
        let p ← elabTermEnsuringType step c.source
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      if proof.containsFVar observe.fvarId! then
        throwErrorAt step "the source step must be independent of the observation"
      prepared := prepared.push (mkApp c.combine proof)
    let names := cases.map fun c => (Name.mkSimple c.label.getString!, BinderInfo.default,
      fun _ => pure c.observer)
    withLocalDecls names fun handlers => do
      let proof := mkAppN recFn (prepared.zipWith (fun a h => mkApp a h) handlers)
      forallBoundedTelescope (← inferType proof) (some (info.numIndices + 1)) fun args _ => do
        mkLambdaFVars (args ++ #[observe] ++ handlers) (mkAppN proof args)

/-- Generate a reusable proof by instantiating the inductive family's own
recursor. Supply only its fixed parameters, leaving its indices abstract. -/
elab "certified_fold% " relation:term:max " returning " certificate:term:max
    " using " "[" steps:term,* "]" : term => do
  let r ← instantiateMVars (← elabTerm relation none)
  let .const name _ := r.getAppFn | throwErrorAt relation "expected an inductive family"
  let .inductInfo info ← getConstInfo name | throwErrorAt relation "expected an inductive family"
  if info.all.length != 1 || r.getAppNumArgs != info.numParams then
    throwErrorAt relation "supply exactly the parameters of a single inductive family"
  let domain ← inferType r
  unless domain.getForallBody.isProp do
    throwErrorAt relation "expected a proposition indexed by the remaining arguments"
  let cert ← elabTermEnsuringType certificate domain
  synthesizeSyntheticMVarsNoPostponing
  let steps := steps.getElems
  if steps.size != info.ctors.length then
    throwError "expected {info.ctors.length} source steps, got {steps.size}"
  generate r (← instantiateMVars cert) info steps

end Complexity.Language.CertifiedFold
