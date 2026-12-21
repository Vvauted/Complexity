/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax.Imports
import Complexity.Language.Verification.CallInduction
import Lean.Meta.Tactic.Simp

/-!
# A curried elimination theorem for a successful source call

This module specializes `Program.induct_eval_at` to an existing source
function. It handles the argument telescope and the proof-dependent
motive. A path generator supplies the cases of the induction step.
The only major premise is the successful observation of the function
itself, including both heaps. No source evaluator is generated.
-/

namespace Complexity.Language.Syntax.Induction

open Lean Meta

/-- All coordinates refer to the same raw source action. -/
structure Entry where
  program : Name
  slot : Name
  args : Name
  onArgs : Name
  action : Name
  parameters : Array Name
  types : Array Lean.Expr
  result : Lean.Expr

/-- Use the actual argument types emitted by the frontend, including
raw handles even if a separate mathematical interface is available. -/
def Entry.read (info : FunctionInfo) : MetaM Entry := do
  let some source := info.source? | throwError "expected a registered source function"
  let name := source.family ++ source.name
  let arity := info.params.size
  forallBoundedTelescope (← inferType (mkConst source.action)) (some arity) fun xs t => do
    let_expr ExceptT _ _ result := t | throwError "expected a source action for {name}"
    let types ← xs.mapM inferType
    if xs.size != arity || types.any (·.hasFVar) || result.hasFVar then
      throwError "expected an ordinary first-order argument list for {name}"
    return {
      program := source.family ++ `program, slot := name.appendAfter "Id"
      args := name.appendAfter "_args", onArgs := name.appendAfter "_onArgs"
      action := source.action, parameters := info.params.map Prod.fst, types, result }

/-- The successful observation in the original curried notation. -/
def Entry.equation (e : Entry) (xs : Array Lean.Expr) (h v f : Lean.Expr) :
    MetaM Lean.Expr := do
  let value ← mkAppOptM ``Except.ok #[some (mkConst ``Fault), some e.result, some v]
  let pair ← mkAppM ``Prod.mk #[value, f]
  mkEq (mkApp (mkAppN (mkConst e.action) xs) h) (← mkAppM ``Part.some #[pair])

private partial def entryTelescope {α : Type} (e : Entry) (bi : BinderInfo)
    (k : Array Lean.Expr → Lean.Expr → MetaM α) (xs : Array Lean.Expr := #[]) : MetaM α := do
  if xs.size < e.types.size then
    return ← withLocalDecl e.parameters[xs.size]! bi e.types[xs.size]! fun x =>
      entryTelescope e bi k (xs.push x)
  withLocalDecl `initial bi (mkConst ``Heap) fun h =>
  withLocalDecl `value bi e.result fun v =>
  withLocalDecl `final bi (mkConst ``Heap) fun f => do
    withLocalDeclD `success (← e.equation xs h v f) fun ok =>
      k (xs ++ #[h, v, f]) ok

/-- The generic principle takes a proposition independent of the
particular proof. Quantifying over the successful equation gives an
arbitrary dependent motive at each reached recursive invocation. -/
def Entry.property (e : Entry) (motive : Lean.Expr) (xs : Array Lean.Expr)
    (initial value final : Lean.Expr) : MetaM Lean.Expr := do
  withLocalDeclD `success (← e.equation xs initial value final) fun ok =>
    mkForallFVars #[ok] (mkAppN motive (xs ++ #[initial, value, final, ok]))

private def lifted (e : Entry) (motive : Lean.Expr) : MetaM Lean.Expr := do
  let body ← entryTelescope e .default fun xs ok => do
    mkLambdaFVars xs (← mkForallFVars #[ok] (mkAppN motive (xs.push ok)))
  mkAppM e.onArgs #[body]

/-- A terminal branch of the source body. The placeholder is abstracted
over all its inputs and replaced by a binder before adding a theorem. -/
structure Handler where
  name : Name
  type : Lean.Expr
  hole : MVarId

/-- Inputs to the path generator. The root result and heap are fixed
by the success. At a leaf the handler instead sees the values computed
along the path. -/
structure Root where
  entry : Entry
  motive : Lean.Expr
  inputs : Array Lean.Expr
  initial : Lean.Expr
  value : Lean.Expr
  final : Lean.Expr
  success : Lean.Expr
  along : Lean.Expr
  handlers : IO.Ref (Array Handler)

abbrev Generator := Root → MetaM Lean.Expr

/-- Use the library's environment quantifier equivalences. In particular
this supplies the correct extensional equality even for an empty argument
environment, which is represented by a dependent function. -/
private partial def curry (e : Entry) (motive target : Lean.Expr)
    (handlers : IO.Ref (Array Handler)) (gen : Generator)
    (xs : Array Lean.Expr := #[]) : MetaM Lean.Expr := do
  let target := target.consumeMData.headBeta.consumeMData
  unless target.isForall do throwError "expected the argument environment"
  let dom := target.bindingDomain!
  let p := mkLambda target.bindingName! .default dom target.bindingBody!
  if xs.size == e.types.size then
    let law ← mkAppM ``Env.forall_nil #[p]
    let_expr Iff _ rhs := ← inferType law | failure
    let step ← forallBoundedTelescope rhs (some 5) fun args _ => do
      let #[h,v,f,success,along] := args | throwError "unexpected source induction premises"
      let body ← gen ⟨e, motive, xs, h, v, f, success, along, handlers⟩
      mkLambdaFVars args body
    return ← mkAppM ``Iff.mpr #[law, step]
  let some env ← whnfUntil dom ``Env | throwError "expected a typed source environment"
  let_expr List.cons _ ty rest := ← whnf env.appArg! | throwError "missing parameter"
  let law ← mkAppOptM ``Env.forall_cons #[some rest, some ty, some p]
  let_expr Iff _ rhs := ← inferType law | failure
  let step ← withLocalDeclD e.parameters[xs.size]! e.types[xs.size]! fun x => do
    let more ← curry e motive (rhs.bindingBody!.instantiate1 x) handlers gen (xs.push x)
    mkLambdaFVars #[x] more
  mkAppM ``Iff.mpr #[law, step]

/-- Finish the theorem with a sequence of ordinary Lean minor premises.
Use the source equation as an explicit final target. All other indices
are implicit and can be recovered from that equation. -/
private def close (e : Entry) (motive proof : Lean.Expr) (handlers : Array Handler) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let names := handlers.map fun arm => (arm.name, BinderInfo.default, fun _ => pure arm.type)
  withLocalDecls names fun cases => do
    let mut table : Std.HashMap MVarId Lean.Expr := {}
    for arm in handlers, h in cases do table := table.insert arm.hole h
    let rule := proof.replace fun t => if t.isMVar then table[t.mvarId!]? else none
    entryTelescope e .implicit fun xs ok => do
      let args := mkAppN (mkConst e.args) (xs.extract 0 e.types.size)
      let arguments := #[args] ++ xs.extract e.types.size xs.size ++ #[ok, ok]
      let body := mkAppN rule arguments
      let result := mkAppN motive (xs.push ok)
      let fields := #[motive] ++ cases ++ xs.push ok
      return (← mkForallFVars fields result, ← mkLambdaFVars fields body)

/-- Generate the closed type and proof. The kernel checks the complete
value when the declaration is realized, including every handler use. -/
def principle (e : Entry) (gen : Generator) : MetaM (Lean.Expr × Lean.Expr) := do
  let domain ← entryTelescope e .default fun xs ok => mkForallFVars (xs.push ok) (mkSort .zero)
  withLocalDeclD `motive domain fun motive => do
    let lifted ← lifted e motive
    let rule ← mkAppM ``Program.induct_eval_at #[mkConst e.program, mkConst e.slot, lifted]
    let handlers ← IO.mkRef #[]
    let step ← curry e motive (← inferType rule).bindingDomain! handlers gen
    let (type, value) ← close e motive (← instantiateMVars (mkApp rule step)) (← handlers.get)
    if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then
      throwError "unresolved dependency in the source induction principle for {e.action}"
    return (type, value)

end Complexity.Language.Syntax.Induction
