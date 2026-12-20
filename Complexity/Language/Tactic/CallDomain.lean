/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.Effects

/-!
# Instantiating the input of a universally quantified helper

An equality with an actual argument tuple, an observation on the
argument or a concrete contents fact can identify a theorem parameter.
This produces suggestions only. The call rule must prove every leaf
of the resulting domain on the actual entry, including any frames.
-/

namespace Complexity.Language.CallDomain

open Lean Meta Elab Tactic

private abbrev Bindings := Array Lean.Expr

private partial def leaves (input : Lean.Expr) : Array Lean.Expr :=
  let t := input.consumeMData.headBeta.consumeMData
  if t.isAppOfArity ``And 2 then leaves t.appFn!.appArg! ++ leaves t.appArg!
  else #[t]

private def observations : MetaM (Array Lean.Expr) := do
  let mut seen : ExprSet := {}
  let mut facts := #[]
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.hasMVar || !(← isProp type) then continue
    for t in leaves type do
      if seen.contains t then continue
      seen := seen.insert t
      facts := facts.push t
  return facts

/-- The two endpoints of a matching problem. Matching a view can
suggest its contents after another function has returned. Keep the
same view and index. Only the final input check can cross heaps. -/
private def matchesFact (request fact : Lean.Expr) : MetaM Bool := do
  unless request.getAppFn == fact.getAppFn do return false
  if request.isAppOfArity ``Buffer.Contents 4 && fact.isAppOfArity ``Buffer.Contents 4 then
    let xs := request.getAppArgs
    let ys := fact.getAppArgs
    for i in [0, 1, 3] do
      unless ← isDefEq xs[i]! ys[i]! do return false
    return true
  if let some (_, l, r) := request.eq? then
    let some (_, l', r') := fact.eq? | return false
    let l := l.consumeMData
    let l' := l'.consumeMData
    unless l.isAppOfArity ``Heap.read 4 && l'.isAppOfArity ``Heap.read 4 do
      return false
    for i in [1, 2, 3] do
      unless ← isDefEq l.getAppArgs[i]! l'.getAppArgs[i]! do return false
    return ← isDefEq r r'
  if request.isForall then return false
  isDefEq request fact

/-- Recurse only after determining at least one new parameter. Each
branch has its own metavariable state. If an observation has several
candidate payloads, retain the alternatives for the domain check. -/
private partial def complete (unknowns leaves facts : Array Lean.Expr) :
    MetaM (Array Bindings) := do
  let before ← unknowns.mapM instantiateMVars
  if before.all (!·.hasMVar) then return #[before]
  for item in leaves do
    let request ← instantiateMVars item
    unless request.hasExprMVar do continue
    let mut options := #[]
    -- First use equalities with the actual arguments or entry heap.
    if let some (_, l, r) := request.eq? then
      if l.hasExprMVar != r.hasExprMVar && !l.isAppOf ``Heap.read && !r.isAppOf ``Heap.read then
        options ← withoutModifyingState do
          if ← isDefEq l r then
            let after ← unknowns.mapM instantiateMVars
            if progressed before after then return ← complete unknowns leaves facts
          return #[]
        if !options.isEmpty then return options
    for fact in facts do
      if request.getAppFn != fact.getAppFn then continue
      let choices ← withoutModifyingState do
        unless ← matchesFact request fact do return #[]
        let after ← unknowns.mapM instantiateMVars
        unless progressed before after do return #[]
        complete unknowns leaves facts
      for choice in choices do
        unless options.contains choice do options := options.push choice
    unless options.isEmpty do return options
  return #[]
where
  progressed (prior later : Bindings) : Bool := Id.run do
    for x in prior, y in later do
      if x.hasExprMVar && !y.hasExprMVar then return true
    return false

/-- A scalar can be supplied through a caller's environment or through
a binder opened at function entry. In either case an earlier name can
already be available for that scalar. -/
private def coordinate? (e : Lean.Expr) : MetaM (Option Nat) := do
  let mut base := e.consumeMData
  if base.isAppOfArity ``Env.head 3 then
    base := base.appArg!.consumeMData
    while base.isAppOfArity ``Env.tail 3 do
      base := base.appArg!.consumeMData
  unless base.isFVar do return none
  return some (← base.fvarId!.getDecl).index

/-- Prefer a name given by an actual input equality over an internal
coordinate. This matters for an array updated using such a scalar.
An outer bound cannot mention the fresh names of a function entry.
Orient only toward an earlier variable. Never rewrite heaps or use a
conclusion about work. -/
private def names? : TacticM (Option MkSimpContextResult) := do
  let mut rules := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t := (← instantiateMVars decl.type).consumeMData
    if t.hasMVar then continue
    let some (ty, l, r) := t.eq? | continue
    let some li ← coordinate? l | continue
    let some ri ← coordinate? r | continue
    if li == ri then continue
    let ty ← whnf ty
    unless ty.isConstOf ``Nat || ty.isConstOf ``Bool do continue
    let proof ← Term.exprToSyntax decl.toExpr
    if li > ri && r.consumeMData.isFVar then
      rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $proof:term))
    else if ri > li && l.consumeMData.isFVar then
      rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| ← $proof:term))
  if rules.isEmpty then return none
  let stx ← `(tactic| simp (config := { failIfUnchanged := false }) only [$rules,*])
  return some (← mkSimpContext stx false)

/-- Changing a name must leave the entire dependent argument list
well-typed. The ordinary domain proof still has to use the equality. -/
private def renameModel (family : Lean.Expr) (ctx : MkSimpContextResult)
    (args : Bindings) : MetaM Bindings := withNewMCtxDepth do
  let mut type := family
  let mut result := #[]
  for x in args do
    let (named, _) ← Meta.simp x ctx.ctx ctx.simprocs
    unless ← isDefEq type.bindingDomain! (← inferType named.expr) do return args
    type := type.bindingBody!.instantiate1 named.expr
    result := result.push named.expr
  return result

/-- The binder types and the precondition are the only available clues.
Normalize with rigid variables before introducing any matching variables.
This avoids unfolding a symbolic heap read or specializing a user's goal. -/
def suggest (family values heap : Lean.Expr) : TacticM (Array Bindings) := do
  let ctx ← SourceGuard.rules
  let requests ← withNewMCtxDepth <| forallTelescope family fun params body => do
    let input := mkApp2 body.getAppArgs[3]! values heap
    let current ← SourcePath.prepareFact ctx input
    return (leaves current).map (·.abstract params)
  -- A conditional payload may not occur in the local context at all.
  -- Ask only about a fully known address, without any family parameters.
  let mut facts ← observations
  for request in requests do
    let some (_, op, _) := request.eq? | continue
    let op := op.consumeMData
    unless op.isAppOfArity ``Heap.read 4 && !op.hasLooseBVars do continue
    let mut present := false
    for fact in facts do
      let some (_, lhs, rhs) := fact.eq? | continue
      if rhs.isAppOf ``Except.ok && (← SourceGuard.sameRead op lhs.consumeMData) then
        present := true
        break
    if present then continue
    if let some (_, h) ← FrameAutomation.framedRead? op then
      facts := facts.push (← inferType h)
  let options ← withNewMCtxDepth do
    let (unknowns, _, _) ← forallMetaTelescope family
    let constraints := requests.map (·.instantiateRev unknowns)
    complete unknowns constraints facts
  if options.isEmpty then return options
  let some names ← names? | return options
  options.mapM fun xs => do renameModel family names xs

end Complexity.Language.CallDomain
