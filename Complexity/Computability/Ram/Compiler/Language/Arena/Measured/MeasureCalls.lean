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
-/

namespace Ram.LanguageCompiler.MeasureCalls

open Lean Meta Elab Tactic
open Complexity.Language.CallEvidence (Entry)

private structure Offer where
  rule : TSyntax `term
  source : TSyntax `term
  observed : Option Nat := none

private structure Choice where
  body : Lean.Expr
  source : Lean.Expr

private def close (label : String) : TacticM Unit := do
  Tactic.normalizeValues
  Tactic.onGoals (CallInputs.closeWith label (pure ()) none)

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
        reasons := reasons.push m!"{offer.rule} and {origin}: {msg}"
      continue
    if let some other := accepted then
      let same ← withNewMCtxDepth do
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
    let pair ← select (← atCall index) current w lim cursor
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

/-- Reuse a measured return and a total specification or an equation
at each call in the reached body. -/
syntax "arena_measure" " +calls" "[" term,+ "]" (" +frame")?
  (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| arena_measure +calls [$pairs,*] $[+frame%$frame]? $[using [$facts,*]]?) => do
    let offers ← pairs.getElems.mapM fun pair => do
      let `(term| ($body, $source)) := pair
        | throwErrorAt pair "expected (measurement, specification or equation)"
      return ({rule := body, source} : Offer)
    MeasureTactic.measure (facts.map (·.getElems) |>.getD #[]) do
      follow (fun _ => pure offers) frame.isSome
      Tactic.onGoals remainingInput

end Ram.LanguageCompiler.MeasureCalls
