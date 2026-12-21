/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax.Induction.Principle
import Complexity.Language.Verification.CallEvidence
import Complexity.Language.Verification.PathControl
import Complexity.Language.Verification.PathHeap
import Complexity.Language.Tactic.Guard

/-!
# Extract handler telescopes from the checked body

The path rules invert a successful invocation. Existentials supply
actual observations and disjunctions supply alternative handlers.
Calls stay opaque. Only the current slot can use the induction hypothesis.
The generator follows premises of the rules and does not evaluate a
second copy of the function.
-/

namespace Complexity.Language.Syntax.Induction

open Lean Meta

initialize registerTraceClass `Complexity.induction

private structure Context where
  root : Root
  entries : Array Entry
  simp : Simp.Context
  fields : Array Lean.Expr
  certified : Bool

private def coordinates : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in SourceGuard.sourceCoordinateRules ++ #[``decide_eq_true_eq, ``decide_eq_false_iff_not,
      ``beq_iff_eq, ``beq_eq_false_iff_ne] do
    if let .thmInfo _ := ← getConstInfo n then
      thms ← thms.addConst n
    else
      thms ← thms.addDeclToUnfold n
  Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

/-- Only use definitional changes in data. Proposition rewrites have
their own equivalence proof below. -/
private def coordinate (ctx : Context) (x : Lean.Expr) : MetaM Lean.Expr := do
  let (r, _) ← Meta.simp x ctx.simp
  if ← isDefEq x r.expr then return r.expr
  return x

private def field (ctx : Context) (name : Name) (proof type : Lean.Expr)
    (k : Context → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD name type fun h => do
    let body ← k { ctx with fields := ctx.fields.push h } h
    return mkApp (← mkLambdaFVars #[h] body) proof

private def fact (ctx : Context) (name : Name) (proof : Lean.Expr)
    (k : Context → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let (r, _) ← Meta.simp (← inferType proof) ctx.simp
  field ctx name (← r.mkEqMP proof) r.expr (fun ctx _ => k ctx)

/-- Do not choose an existential witness. Bind the actual value
supplied by the semantic inversion, with its dependent evidence. -/
private def observed (ctx : Context) (name : Name) (proof : Lean.Expr)
    (k : Context → Lean.Expr → Lean.Expr → MetaM Lean.Expr)
    (expected : Option Lean.Expr := none) : MetaM Lean.Expr := do
  let some ex ← whnfUntil (← inferType proof) ``Exists
    | throwError "expected a reached observation at {name}"
  let_expr Exists α p := ex | failure
  let ty ← match expected with
    | none => coordinate ctx α
    | some ty => pure ty
  let use ← withLocalDeclD name ty fun x =>
    withLocalDeclD `observed (mkApp p x).headBeta fun h => do
      let body ← k { ctx with fields := ctx.fields.push x } x h
      mkLambdaFVars #[x,h] body
  mkAppM ``Exists.elim #[proof, use]

/-- Abstract a branch over just its public inputs and observations.
The synthetic variable lives at the motive, outside the path locals. -/
private def handler (ctx : Context) (result : Lean.Expr) : MetaM Lean.Expr := do
  let r := ctx.root
  let type ← mkForallFVars ctx.fields result
  let index := (← r.handlers.get).size + 1
  let name := Name.mkSimple s!"case{index}"
  trace[Complexity.induction] "handler {name}:{indentExpr type}"
  let outer := ({} : LocalContext).mkLocalDecl r.motive.fvarId! `motive (← inferType r.motive)
  let hole ← mkFreshExprMVarAt outer #[] type .syntheticOpaque
  r.handlers.modify (·.push ⟨name, type, hole.mvarId!⟩)
  return mkAppN hole ctx.fields

private def finish (ctx : Context) (path : Lean.Expr) : MetaM Lean.Expr := do
  let r := ctx.root
  let valueEq ← mkAppM ``And.left #[path]
  let heapEq ← mkAppM ``And.right #[path]
  let_expr Eq _ val _ := (← inferType valueEq).headBeta | throwError "missing return equality"
  let_expr Eq _ heap _ := (← inferType heapEq).headBeta | throwError "missing final heap equality"
  let val ← coordinate ctx val
  let heap ← coordinate ctx heap
  let property := r.entry.property r.motive r.inputs r.initial
  let branch ← handler ctx (← property val heap)
  let changeValue ← withLocalDeclD `out r.entry.result fun v => do
    mkCongrArg (← mkLambdaFVars #[v] (← property v heap)) valueEq
  let changeHeap ← withLocalDeclD `exitHeap (mkConst ``Heap) fun f => do
    mkCongrArg (← mkLambdaFVars #[f] (← property r.value f)) heapEq
  mkEqMP changeHeap (← mkEqMP changeValue branch)

private def slot? (ctx : Context) (fn : Lean.Expr) : MetaM (Option Entry) := do
  for e in ctx.entries do
    if ← isDefEq fn (mkConst e.slot) then return some e
  return none

/-- Install either view of the same reached invocation. The continuation
uses the equation in both cases, so the IH and the next heap do not depend
on the presentation chosen by the author. -/
private def callField (ctx : Context) (proof equation slot args initial v final : Lean.Expr)
    (k : Context → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  unless ctx.certified do return ← field ctx `callEq proof equation k
  let pg := mkConst ctx.root.entry.program
  let ty ← mkAppM ``CallEvidence #[pg, slot, args, initial, v, final]
  let evidence ← mkAppM ``CallEvidence.mk #[proof]
  field ctx `call evidence ty fun ctx call => do
    k ctx (← mkAppM ``CallEvidence.success #[call])

/-- Recover the curried arguments when a source header is available.
Imported slots without a header keep their exact table coordinates. -/
private def called (ctx : Context) (callee : Option Entry)
    (v final pair : Lean.Expr) (k : Context → Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  let h ← mkAppM ``And.left #[pair]
  let both ← mkAppM ``And.right #[pair]
  let next ← mkAppM ``And.right #[both]
  let_expr Eq _ lhs _ := (← inferType h).headBeta | failure
  let_expr Program.eval _ _ fn env heap := lhs | failure
  let some e := callee | do
    unless ctx.certified do return ← fact ctx `callEq h (fun ctx => k ctx next)
    return ← callField ctx h (← inferType h) fn (← coordinate ctx env)
      (← coordinate ctx heap) v final (fun ctx _ => k ctx next)
  let mut args := #[]
  let mut rest ← coordinate ctx env
  for _ in e.parameters do
    let some c ← whnfUntil rest ``Env.cons
      | throwError "could not recover the arguments of {e.action}"
    args := args.push (← coordinate ctx c.getAppArgs[2]!)
    rest := c.getAppArgs[3]!
  let initial ← coordinate ctx heap
  callField ctx h (← e.equation args initial v final) (mkConst e.slot)
      (mkAppN (mkConst e.args) args) initial v final fun ctx eq => do
    if e.slot != ctx.root.entry.slot then return ← k ctx next
    let ih := mkApp2 (← mkAppM ``And.left #[both]) (← mkEqRefl (mkConst e.slot)) eq
    let type := mkAppN ctx.root.motive (args ++ #[initial, v, final, eq])
    field ctx `ih ih type (fun ctx _ => k ctx next)

/-- Bind the witnesses of an observation, then each proof in its
conjunction. The last component of the conjunction is the continuation. -/
private def observations (ctx : Context) (proof : Lean.Expr)
    (values facts : List Name) (k : Context → Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  match values, facts with
  | name :: more, _ =>
    observed ctx name proof fun ctx _ rest => observations ctx rest more facts k
  | [], name :: more =>
    fact ctx name (← mkAppM ``And.left #[proof]) fun ctx => do
      observations ctx (← mkAppM ``And.right #[proof]) [] more k
  | [], [] => k ctx proof

/-- Each alternative has its own telescope and continuation. -/
private def alternatives (ctx : Context) (proof : Lean.Expr)
    (left right facts : List Name) (k : Context → Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  let_expr Or yes no := ← inferType proof | throwError "expected two source alternatives"
  let branch := fun sel values => withLocalDeclD `taken sel fun chosen => do
    mkLambdaFVars #[chosen] (← observations ctx chosen values facts k)
  mkAppM ``Or.elim #[proof, ← branch yes left, ← branch no right]

private partial def walk (ctx : Context) (path : Lean.Expr) : MetaM Lean.Expr := do
  checkSystem "specializing source induction"
  let ty := (← inferType path).consumeMData.headBeta.consumeMData
  if ty.isAppOf ``ScopeExit then
    return ← fact ctx `safe (← mkAppM ``ScopeExit.safe #[path]) fun ctx => do
      walk ctx (← mkAppM ``ScopeExit.next #[path])
  if ty.isAppOf ``And then return ← finish ctx path
  if ty.isConstOf ``False then
    let r := ctx.root
    return ← mkFalseElim (← r.entry.property r.motive r.inputs r.initial r.value r.final) path
  let some evidence ← whnfUntil ty ``PathEvidence
    | throwError "expected a reached statement or a returned result{indentExpr ty}"
  let_expr PathEvidence _ _ _ _ _ body _ _ _ := evidence
    | throwError "unexpected path predicate"
  let stmt ← whnf body
  trace[Complexity.induction] "observing {stmt.getAppFn}"
  match stmt.getAppFn.constName? with
  | some ``Stmt.letPrim => walk ctx (← mkAppM ``PathEvidence.letPrim #[path])
  | some ``Stmt.seq => walk ctx (← mkAppM ``PathEvidence.seq #[path])
  | some ``Stmt.skip => walk ctx (← mkAppM ``PathEvidence.skip #[path])
  | some ``Stmt.assign => walk ctx (← mkAppM ``PathEvidence.assign #[path])
  | some ``Stmt.ret => walk ctx (← mkAppM ``PathEvidence.ret #[path])
  | some ``Stmt.scope => walk ctx (← mkAppM ``PathEvidence.scope #[path])
  | some ``Stmt.read =>
    observations ctx (← mkAppM ``PathEvidence.read #[path]) [`valueRead] [`loaded] walk
  | some ``Stmt.write =>
    observations ctx (← mkAppM ``PathEvidence.write #[path]) [`storedHeap] [`stored] walk
  | some ``Stmt.readNode =>
    observations ctx (← mkAppM ``PathEvidence.readNode #[path]) [`head, `tail] [`found] walk
  | some ``Stmt.consNode =>
    observations ctx (← mkAppM ``PathEvidence.consNode #[path]) [`node, `newHeap] [`linked] walk
  | some ``Stmt.alloc =>
    observations ctx (← mkAppM ``PathEvidence.alloc #[path]) [`buffer, `newHeap] [`allocated] walk
  | some ``Stmt.slice =>
    observations ctx (← mkAppM ``PathEvidence.slice #[path]) [`view] [`sliced] walk
  | some ``Stmt.call =>
    let callee ← slot? ctx stmt.getAppArgs[3]!
    observed ctx `result (← mkAppM ``PathEvidence.call #[path]) (expected := callee.map (·.result))
      fun ctx v outcome =>
        observed ctx `returnedHeap outcome fun ctx heap pair => called ctx callee v heap pair walk
  | some ``Stmt.ite =>
    alternatives ctx (← mkAppM ``PathEvidence.branch #[path]) [] [] [`test] walk
  | some ``Stmt.matchOption =>
    alternatives ctx (← mkAppM ``PathEvidence.matchOption #[path]) [] [`payload] [`selected] walk
  | some ``Stmt.while =>
    alternatives ctx (← mkAppM ``PathEvidence.loop #[path]) [`exitState]
      [`exitValue, `exitState] [`loopRun, `reached] walk
  | _ => throwError "unhandled statement in {ctx.root.entry.action}: {stmt.getAppFn}"

/-- Specialize the source induction rule using the registered function
names of this table. Only cells and calls observed on a path become
arguments of its handler. -/
def generate (entry : Entry) (table : Array Entry) (certified := false) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let simp ← coordinates
  principle entry fun root => do
    let path ← mkAppM ``PathEvidence.of_eval_at #[root.success, root.along]
    walk ⟨root, table, simp, root.inputs.push root.initial, certified⟩ path

end Complexity.Language.Syntax.Induction
