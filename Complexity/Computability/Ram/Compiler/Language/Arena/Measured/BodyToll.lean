/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-!
# Infer a local toll for a recursive body

`body_toll% program fn using [(helper, measured), ...]` reads the
price expressions of the measured return rules. The outer body pays
the invocation and initialization of each recursive call. Recursive
child body charges are accounted for separately by induction.

This term proposes a natural coefficient. It is not a bound theorem.
A path proof must still pay for the actual chosen path, its helpers
and every recursive invocation. Helper measurements must be uniform
in the arguments left open at this use.
-/

namespace Ram.LanguageCompiler.BodyToll

open Lean Meta Elab

private structure Table where
  program : Lean.Expr
  root : Lean.Expr
  helpers : Array (Lean.Expr × Lean.Expr)

private def Table.price (t : Table) (fn : Lean.Expr) : MetaM Lean.Expr := do
  if ← isDefEq t.root fn then return mkNatLit 0
  for (other, price) in t.helpers do
    if ← isDefEq other fn then return price
  throwError "no helper measurement for {fn} in {t.program}"

private def structuralRule (stmt : Lean.Expr) : MetaM Name := do
  match stmt.getAppFn.constName? with
  | some ``Complexity.Language.Stmt.letPrim => return ``ArenaReturns.letPrim
  | some ``Complexity.Language.Stmt.read => return ``ArenaReturns.read
  | some ``Complexity.Language.Stmt.ite => return ``ArenaReturns.branch
  | some ``Complexity.Language.Stmt.ret => return ``ArenaReturns.ret
  | some ``Complexity.Language.Stmt.call => return ``ArenaReturns.call_at
  | some ``Complexity.Language.Stmt.seq =>
    let first ← whnf stmt.getAppArgs[3]!
    if first.isAppOf ``Complexity.Language.Stmt.write then return ``ArenaReturns.write_then
    throwError "unsupported sequence in body_toll%{indentExpr first}"
  | _ => throwError "unsupported instruction in body_toll%{indentExpr stmt}"

/-- Specialize the return rule's conclusion to this source statement.
Fill its child prices, then read the resulting expression. No proof of
a successful execution or its side conditions is assumed here. -/
private partial def infer (table : Table) (code : Lean.Expr) : MetaM Lean.Expr := do
  checkSystem "reading a local toll"
  let stmt ← whnf code
  let rule ← structuralRule stmt
  let (params, _, conclusion) ← forallMetaTelescope (← inferType (mkConst rule))
  let_expr ArenaReturns _ pg _ _ _ _ _ shape _ _ _ result := conclusion
    | throwError "expected a return rule for {rule}"
  unless ← isDefEq pg table.program <&&> isDefEq shape stmt do
    throwError "cannot apply the price shape of {rule} to{indentExpr stmt}"
  let mut atCallee := rule == ``ArenaReturns.call_at
  for x in params do
    let type ← instantiateMVars (← inferType x)
    let_expr ArenaReturns _ _ _ _ _ _ _ child _ _ _ cost := type.getForallBody | continue
    let price ← if atCallee then do
        let_expr Complexity.Language.Stmt.call _ _ _ fn _ _ := stmt | failure
        pure (← table.price fn)
      else do
        if child.hasLooseBVars || child.hasMVar then
          throwError "the continuation of {rule} is not a fixed statement"
        infer table child
    atCallee := false
    unless ← isDefEq cost price do
      throwError "incompatible child price in {rule}"
  let result ← instantiateMVars result
  if result.hasMVar then throwError "unresolved local price in {rule}{indentExpr result}"
  return result

/-- A helper has a known table slot and a body measurement at that
slot. Its core price must be independent of any remaining binders. -/
private def helper (table : Table) (pair : TSyntax `term) :
    TermElabM (Lean.Expr × Lean.Expr) := do
  let `(term| ($slot, $measurement)) := pair
    | throwErrorAt pair "expected a pair (function index, measured body)"
  let fn ← Term.elabTermEnsuringType slot (← inferType table.root)
  let thm ← Term.elabTerm measurement none
  Term.synthesizeSyntheticMVarsNoPostponing
  let fn ← instantiateMVars fn
  if fn.hasMVar then throwErrorAt slot "specify the helper slot"
  withNewMCtxDepth do
    if ← isDefEq fn table.root then
      throwErrorAt slot "the recursive body is accounted for separately"
    for (existing, _) in table.helpers do
      if ← isDefEq fn existing then throwErrorAt slot "duplicate helper slot"
  let (_, _, type) ← forallMetaTelescope (← inferType thm)
  let some t ← whnfUntil type ``ArenaReturns
    | throwErrorAt measurement "expected a measured return at this slot"
  let_expr ArenaReturns _ pg _ _ _ _ _ stmt _ _ _ work := t | failure
  let body ← mkAppM ``Complexity.Language.Program.body #[table.program, fn]
  unless ← isDefEq pg table.program <&&> isDefEq body stmt do
    throwErrorAt measurement "the measurement is for another program or body"
  let work ← instantiateMVars work
  if work.hasMVar then throwErrorAt measurement "supply the parameters that determine the helper's work"
  return (fn, work)

/-- Propose a coefficient using the same local arithmetic as the measured rules. -/
syntax "body_toll% " term:max term:max (" using " "[" term,+ "]")? : term

elab_rules : term
  | `(body_toll% $pg $slot $[using [$pairs,*]]?) => Term.withoutErrToSorry do
    let program ← Term.elabTerm pg none
    let root ← Term.elabTerm slot none
    Term.synthesizeSyntheticMVarsNoPostponing
    let program ← instantiateMVars program
    let root ← instantiateMVars root
    if program.hasMVar || root.hasMVar then throwError "specify the program and function index"
    let body ← mkAppM ``Complexity.Language.Program.body #[program, root]
    let mut table := Table.mk program root #[]
    for pair in (pairs.map (·.getElems) |>.getD #[]) do
      table := { table with helpers := table.helpers.push (← helper table pair) }
    withNewMCtxDepth (infer table body)

end Ram.LanguageCompiler.BodyToll
