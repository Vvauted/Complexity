/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.State
import Complexity.Language.Tactic.ReadEvidence
import Lean.Elab.Tactic.Simp
import Lean.Meta.Tactic.Rewrite
import Lean.Meta.Transform

/-!
# Local evidence for a reached source test

The input is a typed Boolean atom at the current source state. A
successful decision includes an equality to the selected Boolean.
Only the test is simplified. Two successful loads give an equality of
payloads only after comparing their full input coordinates.

The procedure can decline a test. It neither splits an unknown test
nor chooses a bound or a new value for an undetermined input.
-/

namespace Complexity.Language.SourceGuard

open Lean Meta Elab Tactic

/-- Shared source-coordinate reductions. These do not unfold range predicates,
source contracts, compiled code or native equivalence records. -/
def sourceCoordinateRules : Array Name := #[
  ``Complexity.Language.Prim.eval, ``Complexity.Language.Atom.eval,
  ``Complexity.Language.Args.eval,
  ``Complexity.Language.Env.cons_here, ``Complexity.Language.Env.cons_there,
  ``Complexity.Language.Env.head_cons, ``Complexity.Language.Env.tail_cons,
  ``Complexity.Language.Env.get_tail, ``Complexity.Language.Env.set_here,
  ``Complexity.Language.Env.set_there,
  ``Complexity.Language.State.locals_enter, ``Complexity.Language.State.heap_enter,
  ``Complexity.Language.State.locals_restore, ``Complexity.Language.State.heap_restore,
  ``Complexity.Language.State.locals_cons, ``Complexity.Language.State.heap_cons,
  ``Complexity.Language.State.locals_tail, ``Complexity.Language.State.heap_tail,
  ``Complexity.Language.State.locals_set, ``Complexity.Language.State.heap_set,
  ``Complexity.Language.State.tail_cons,
  ``Complexity.Language.Value, ``Complexity.Language.CellValue,
  ``Complexity.Language.CellTy.toValue, ``Complexity.Language.CellTy.ofValue,
  ``Complexity.Language.CellTy.toTy]

/-- Compare typed accesses without reducing the heap operation. Stores
also have to agree on the payload. A coincident result is insufficient. -/
def sameAccess (a b : Lean.Expr) : MetaM Bool := withNewMCtxDepth do
  unless a.isAppOfArity ``Complexity.Language.Heap.read 4 ||
      a.isAppOfArity ``Complexity.Language.Heap.write 5 do return false
  unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return false
  for x in a.getAppArgs, y in b.getAppArgs do
    unless ← isDefEq x y do return false
  return true

/-- Check the four inputs of two unexpanded reads. -/
def sameRead (a b : Lean.Expr) : MetaM Bool := do
  if !a.isAppOf ``Complexity.Language.Heap.read then return false
  sameAccess a b

/-- A named entry can still hide a projection after simplifying the local
operations. Expose a variable or literal for index arithmetic without
unfolding the user's array, heap or mathematical model. -/
def readAddress (op : Lean.Expr) : MetaM Lean.Expr := do
  unless op.isAppOfArity ``Heap.read 4 do return op
  let i ← Meta.transform op.appArg! (post := fun e => do
    unless e.isAppOfArity ``Env.get 4 || e.isAppOfArity ``Env.head 3 do return .done e
    let v ← whnf e
    if v.isFVar || v.isRawNatLit then return .done v
    return .done e)
  return mkApp op.appFn! i

/-- Prepare source projections only. The rules contain no local evidence. -/
def rules : TacticM MkSimpContextResult := do
  let names ← sourceCoordinateRules.mapM fun rule =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent rule):ident)
  let stx ← `(tactic| simp only [$names,*, decide_eq_true_eq,
    Bool.false_eq_true, Nat.succ_ne_zero, Nat.add_one_ne_zero])
  mkSimpContext stx false

/-- Rewrite a fresh successful load only if the test uses its value
and there is a matching observation. The observation can use a
definitionally equal expression for the address. -/
private def identifyLoads (g : MVarId) (initial : Simp.Result) (contents : Bool) :
    MetaM Simp.Result := do
  let mut result := initial
  let mut seen : Array (Lean.Expr × Lean.Expr) := #[]
  for decl in ← getLCtx do
    let type := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    let some (_, read, ok) := type.eq? | continue
    let read := read.consumeMData
    let ok := ok.consumeMData
    unless read.isAppOfArity ``Heap.read 4 && ok.isAppOf ``Except.ok &&
        !type.hasMVar do continue
    let payload := ok.appArg!.consumeMData
    if payload.isFVar && result.expr.containsFVar payload.fvarId! then
      let observation ← match ← seen.findM? (fun (other, _) => sameRead read other) with
        | some (_, h) => pure (some h)
        | none =>
          if contents then ReadEvidence.lookup? read else pure none
      if let some h := observation then
        let eq ← mkAppM ``Except.ok.inj #[← mkEqTrans (← mkEqSymm decl.toExpr) h]
        let rw ← g.rewrite result.expr eq
        unless rw.mvarIds.isEmpty do failure
        result := { expr := rw.eNew, proof? := some (← mkEqTrans (← result.getProof) rw.eqProof) }
    seen := seen.push (read, decl.toExpr)
  return result

/-- Strict order also distinguishes unequal values in either direction. -/
private def orderConsequence (p t h : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let strict := t.isAppOfArity ``LT.lt 4
  unless (strict || t.isAppOfArity ``LE.le 4) && t.getAppArgs[0]!.isConstOf ``Nat do
    return none
  let equals := p.isAppOfArity ``Eq 3
  unless equals || p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4 do return none
  let x := p.appFn!.appArg!
  let y := p.appArg!
  let a := t.appFn!.appArg!
  let b := t.appArg!
  if strict && (← isDefEq x a) && (← isDefEq y b) then
    if equals then return some (← mkEqFalse (← mkAppM ``Nat.ne_of_lt #[h]))
    if p.isAppOf ``LE.le then return some (← mkEqTrue (← mkAppM ``Nat.le_of_lt #[h]))
  if (← isDefEq x b) && (← isDefEq y a) then
    if p.isAppOf ``LT.lt then
      let rule := if strict then ``Nat.not_lt_of_gt else ``Nat.not_lt_of_ge
      return some (← mkEqFalse (← mkAppM rule #[h]))
    if strict && equals then return some (← mkEqFalse (← mkAppM ``Nat.ne_of_gt #[h]))
    if strict && p.isAppOf ``LE.le then return some (← mkEqFalse (← mkAppM ``Nat.not_le_of_gt #[h]))
  return none

/-- Resolve a scalar comparison or its negation without simplifying
any caller hypotheses. -/
private def compareTest (p : Lean.Expr) : MetaM Lean.Expr := do
  if p.isConstOf ``True || p.isConstOf ``False then return ← mkEqRefl p
  if let some (_, x, y) := p.eq? then
    if ← isDefEq x y then return ← mkEqTrue (← mkEqRefl x)
  let neg := mkNot p
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    if t.hasMVar then continue
    let h := decl.toExpr
    if t.getAppFn == p.getAppFn && (← isDefEq t p) then return ← mkEqTrue h
    if (t.isAppOf ``Not || t.isAppOf ``Ne) && (← isDefEq t neg) then
      return ← mkEqFalse h
    if let some consequence ← orderConsequence p t h then return consequence
  throwError "no direct evidence for {p}"

/-- Return the selected direction and a proof of the exact source
test. The proof must not constrain any pending terms in the caller. -/
def select (ctx : MkSimpContextResult) (g : MVarId) (atom entry : Lean.Expr)
    (contents := false) : MetaM (Bool × Lean.Expr) := g.withContext do
  withNewMCtxDepth do
    if atom.hasMVar || entry.hasMVar then failure
    let locals ← mkAppM ``State.locals #[entry]
    let value ← mkAppM ``Atom.eval #[atom, locals]
    let test ← mkEq value (mkConst ``Bool.true)
    let (simple, _) ← Meta.simp test ctx.ctx ctx.simprocs
    let clean ← identifyLoads g simple contents
    let verdict ← compareTest clean.expr
    let decided ← mkEqTrans (← clean.getProof) verdict
    let positive := (← inferType verdict).appArg!.isConstOf ``True
    let proof ← if positive then mkOfEqTrue decided else do
      mkAppM ``Iff.mpr #[mkApp (mkConst ``Bool.eq_false_iff) value, ← mkOfEqFalse decided]
    let proof ← instantiateMVars proof
    if proof.hasMVar then failure
    return (positive, proof)

end Complexity.Language.SourceGuard
