/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Complexity.Language.Tactic.CallEvidence

/-!
# Measured calls on an observed execution path

`arena_measure +calls [(measured, source), ...]` selects a pair at
each reached call. The source proof can also be an equation for the
actual arguments and heap. The measurement must match the same body,
entry width, heap, limit and cursor. Inferred costs do not participate
in selection. A helper may be used more than once.

With `recursive source`, local measurements under binders are also
eligible. They are paired with `source` only when that call is reached.
An induction hypothesis is applied at the reached arguments, including
its ordinary decrease and safety premises.
-/

namespace Ram.LanguageCompiler.MeasureCalls

open Lean Meta Elab Tactic
open Complexity.Language.CallEvidence (Entry)

private structure Offer where
  rule : TSyntax `term
  source : TSyntax `term
  observed : Option Nat := none
  localProof : Option Lean.Expr := none

private structure Choice where
  body : Lean.Expr
  source : Lean.Expr

/-- A recursive hypothesis may name an argument which the program
computes by arithmetic. Open at most one such definition on a failed
numeric bound. Do not recursively unfold the algorithm, its invariants
or a price recurrence. The new target must be definitionally equal. -/
private def arithmeticAlias : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``LT.lt 4 || target.isAppOfArity ``LE.le 4 do failure
  let args := target.getAppArgs
  unless args[0]!.isConstOf ``Nat do failure
  let mut newArgs := args
  for j in #[2, 3] do
    let x := args[j]!.consumeMData
    let some name := x.getAppFn.constName? | continue
    let numeric := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod,
      ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.succ, ``min, ``max]
    if numeric.contains name || name == ``HPow.hPow || name == ``OfNat.ofNat then continue
    let some value ← unfoldDefinition? x | continue
    let value := value.consumeMData.headBeta.consumeMData
    let some head := value.getAppFn.constName? | continue
    if numeric.contains head then newArgs := newArgs.set! j value
  if newArgs == args then failure
  replaceMainGoal [← goal.replaceTargetDefEq (mkAppN target.getAppFn newArgs)]
  evalTactic (← `(tactic| omega))

private def close (label : String) : TacticM Unit := do
  Tactic.normalizeValues
  Tactic.onGoals (CallInputs.closeWith label (pure ()) (some arithmeticAlias))

private def checkPre (current : Entry) (spec : Lean.Expr) : TacticM Unit := do
  let some type ← whnfUntil (← inferType spec) ``Complexity.Language.FunctionTotal | failure
  let_expr Complexity.Language.FunctionTotal _ _ _ pre _ := type | failure
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkApp2 pre current.values current.heap)
  let old ← getGoals
  try
    setGoals [goal.mvarId!]
    focusAndDone (close "callee input")
  finally
    setGoals old

private def select (offers : Array Offer) (current : Entry) (w limit cursor : Lean.Expr) :
    TacticM Choice := withMainContext do
  let body ← mkAppM ``Complexity.Language.Program.body #[current.program, current.fn]
  let state ← mkAppM ``Complexity.Language.State.mk #[current.values, current.heap]
  let matchEntry := fun (type : Lean.Expr) => do
    let some measurement ← whnfUntil type ``ArenaReturns
      | throwError "expected a measured returning body"
    let_expr ArenaReturns _ pg width lim _ _ _ stmt entry start _ _ := measurement | failure
    unless ← isDefEq width w <&&> isDefEq lim limit <&&> isDefEq start cursor <&&>
        isDefEq entry state <&&> isDefEq pg current.program <&&> isDefEq stmt body do
      throwError "measurement does not apply at this heap, width, limit, cursor or body"
  let mut accepted : Option Choice := none
  let mut reasons : Array MessageData := #[]
  for offer in offers do
    let result ← Tactic.tryCatchRestore (do
      let spec ← Complexity.Language.CallEvidence.source current offer.source
        (close "source premise")
      checkPre current spec
      let run ← Complexity.Language.CallEvidence.specialize offer.rule matchEntry
        (close "measured call premise")
      return Except.ok ({body := run, source := spec} : Choice)) fun err =>
        pure (Except.error err.toMessageData)
    let .ok choice := result | do
      if let .error msg := result then
        let origin := match offer.observed with
          | some n => m!"observed call {n}"
          | none => m!"{offer.source}"
        let candidate := match offer.localProof with
          | some h => m!"local measurement {h}"
          | none => m!"{offer.rule}"
        reasons := reasons.push m!"{candidate} and {origin}: {msg}"
      continue
    if let some other := accepted then
      -- Do not expand two arbitrary recursive budget definitions to
      -- break a tie. An explicit offer disambiguates inequivalent prices.
      let same ← withNewMCtxDepth <| withReducible do
        isDefEq (← inferType other.source) (← inferType choice.source) <&&>
          isDefEq (← inferType other.body) (← inferType choice.body)
      unless same do
        throwError "ambiguous measured call to {current.fn}. Supply one applicable pair"
    accepted := some choice
  let some choice := accepted
    | throwError "no pair for {current.fn} on heap{indentExpr current.heap}\n{MessageData.joinSep reasons.toList m!"\n"}"
  return choice

private def provide (proof : Lean.Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  unless ← isDefEq (← g.getType) (← inferType proof) do
    throwError "the selected proof cannot be applied at this call{indentExpr (← inferType proof)}"
  g.assign proof
  replaceMainGoal []

/-- Replay proposals only at reached calls. The call rule retains all
range and depth requirements, even when the caller never reads the return. -/
private partial def follow (atCall : Nat → TacticM (Array Offer)) (frame : Bool)
    (index : Nat := 0) : TacticM Unit := do
  checkSystem "measuring a call path"
  MeasureTactic.advance frame
  Tactic.onGoals <| withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
    let_expr ArenaReturns _ pg w lim _ _ _ stmt entry cursor _ _ := target | return
    unless stmt.isAppOf ``Complexity.Language.Stmt.call do return
    if w.hasExprMVar || lim.hasExprMVar || cursor.hasExprMVar || entry.hasExprMVar then
      throwError "fix the entry, width, limit and cursor before measuring a call"
    let current ← Complexity.Language.CallEvidence.entry pg stmt entry
    let offers ← atCall index
    if offers.isEmpty then
      throwError "no local measured proof for {current.fn} at this call"
    let pair ← select offers current w lim cursor
    FramedCall.resumeCall
      (Tactic.invokeMeasured (provide pair.body) (provide pair.source))
      (do Resume.openPost true none; follow atCall frame (index + 1))

/-- Signature transport can leave reflexive equalities. An optional
node carries only a tag, whose range follows from positive word width.
Neither rule supplies evidence about the pointed-to heap object. -/
private def remainingInput : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if target.hasExprMVar then return
  if target.isAppOf ``Eq then
    discard <| tryTactic (evalTactic (← `(tactic| rfl)))
  if target.isAppOf ``ValueFits then
    discard <| tryTactic <| focusAndDone <| evalTactic (← `(tactic|
      (apply ValueFits.option_node; first | assumption | omega)))

/-- The exact child equations come from one explicit outer success.
Use only the next equation and still check all entry coordinates. -/
def fromTrace (calls : Array Lean.Expr) (measures : Array (TSyntax `term)) (frame : Bool) :
    TacticM Unit :=
  MeasureTactic.measure #[] do
    follow (fun i => do
      let some proof := calls[i]? | throwError "no observation of call {i + 1} in this source path"
      if measures.isEmpty then throwError "supply the measurement for call {i + 1}"
      let source ← Term.exprToSyntax proof
      return measures.map fun rule => { rule, source, observed := some (i + 1) }) frame
    Tactic.onGoals remainingInput

/-- Walk through the binders of an induction hypothesis without
reducing the measured predicate itself. Other hypotheses can still
serve as premises, but are never considered child measurements. -/
private partial def measuredFamily (type : Lean.Expr) : MetaM Bool := do
  checkSystem "looking for recursive measurements"
  let type := type.consumeMData.headBeta.consumeMData
  if type.isForall then
    return ← forallTelescope type fun _ result => measuredFamily result
  if type.isAppOf ``Eq || type.isAppOf ``LE.le || type.isAppOf ``LT.lt then return false
  if (← whnfUntil type ``ArenaReturns).isSome then return true
  let t ← withReducible (whnf type)
  if t.isForall then return ← measuredFamily t
  return false

private def localOffers (source : TSyntax `term) : TacticM (Array Offer) :=
    withMainContext do
  let mut candidates := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if type.hasExprMVar then continue
    if ← withNewMCtxDepth (measuredFamily type) then
      let rule ← Term.exprToSyntax decl.toExpr
      candidates := candidates.push ({rule, source, localProof := some decl.toExpr} : Offer)
  return candidates

/-- Reuse a measured return and a total specification or an equation
at each call in the reached body. With `recursive`, infer the proof
for each child from the local measured hypotheses. -/
syntax "arena_measure" " +calls" ("[" term,+ "]")? (&"recursive" term:max)? (" +frame")?
  (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| arena_measure +calls $[[$pairs,*]]? $[recursive $spec]? $[+frame%$frame]? $[using [$facts,*]]?) =>
    withoutRecover <| focus <| withMainContext do
    if pairs.isNone && spec.isNone then
      throwError "supply a list of (measurement, source) pairs or a recursive specification"
    let offers ← (pairs.map (·.getElems) |>.getD #[]).mapM fun pair => do
      let `(term| ($body, $source)) := pair
        | throwErrorAt pair "expected (measurement, specification or equation)"
      return ({rule := body, source} : Offer)
    let locals ← match spec with
      | some theoremTerm => localOffers theoremTerm
      | none => pure #[]
    let offers := offers ++ locals
    MeasureTactic.measure (facts.map (·.getElems) |>.getD #[]) do
      follow (fun _ => pure offers) frame.isSome
      Tactic.onGoals remainingInput

end Ram.LanguageCompiler.MeasureCalls
