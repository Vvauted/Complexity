/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.Access
import Complexity.Language.Tactic.CallSelection
import Complexity.Language.Tactic.Observations
import Complexity.Language.Verification.PathCalls
import Complexity.Language.Verification.PathEffects
import Complexity.Language.Verification.PathRules
import Lean.Meta.Tactic.Apply

/-!
# Execute the known prefix of a source WP proof

`source_path using [read, write]` follows the reached statements of a
`TotalWP` goal. It stops at the mathematical postcondition, a decision
without evidence, or an operation for which it lacks a rule or an
observation. No callee body or loop is unfolded. A normal continuation
sees the actual updated state. A return bypasses the remaining sequence.

The hint list is optional. A successful access in the context can be
used regardless of its position. The entire typed operation, including
the input heap and a store's payload, must match. Stopping leaves the
last proved prefix in place and no guessed witness in the remaining goal.

With `+reads`, try explicitly selected indexed read rules and then
current buffer contents if an equation is missing. Infer each index
from the reached statement. A rule must establish its preconditions,
including the bound for that index.

`+access` also constructs stores from current contents and a proved
index bound. It retains the successful operation at every intermediate
heap and can recover a previously updated view through later writes.

Use `source_path calls [first, second]` to cross helper boundaries. Give
one total contract per reached call. Append `via embedding` for helpers
imported through the same function table. A missing precondition remains a
goal in the entry context. The continuation uses the actual returned
heap, even for a discarded result. No budget premise is introduced.
-/

namespace Complexity.Language.SourcePath

open Lean Meta Elab Tactic

initialize registerTraceClass `Complexity.sourcePath

private def advance (ctx : MkSimpContextResult) (indexed : Option (Array Lean.Expr))
    (g : MVarId) (stmt entry : Lean.Expr) : MetaM MVarId := do
  if stmt.isAppOf ``Stmt.read then return ← SourceAccess.step g ``TotalWP.read ctx indexed
  if stmt.isAppOf ``Stmt.write then return ← SourceAccess.step g ``TotalWP.write ctx none
  if stmt.isAppOfArity ``Stmt.ite 6 then
    let atom := stmt.getAppArgs[3]!
    let (yes, h) ← SourceGuard.select ctx g atom entry
    let name := if yes then ``TotalWP.ite_true else ``TotalWP.ite_false
    let [test, rest] ← g.apply (mkConst name) | failure
    unless ← isDefEq (← test.getType) (← inferType h) do failure
    test.assign h
    return rest
  let name ← match stmt.getAppFn.constName? with
    | some ``Stmt.skip => pure ``TotalWP.skip
    | some ``Stmt.ret => pure ``TotalWP.ret
    | some ``Stmt.assign => pure ``TotalWP.assign
    | some ``Stmt.letPrim => pure ``TotalWP.letPrim
    | some ``Stmt.seq => pure ``TotalWP.seq_step
    | _ => failure
  let [next] ← g.apply (mkConst name) | failure
  return next

/-- The source checker needs no compiler or price information. Normalize
exactly as in the actual call rule, including signature transport. -/
private def localContracts (helpers : Array (TSyntax `term))
    (embedding : Option (TSyntax `term)) : TacticM (Array CallSelection.Candidate) := do
  let transport : Option (CallSelection.Candidate → TacticM Lean.Expr) :=
    embedding.map fun bridge c => do
      let proof ← Term.exprToSyntax c.proof
      elabTerm (← `(FunctionTotal.renameCalls $bridge $proof)) none
  CallSelection.collect helpers (·.isAppOfArity ``FunctionTotal 5) true
    "expected a determined FunctionTotal or successful evaluation proof" transport

private def choose (ctx : MkSimpContextResult) (pool : Array CallSelection.Candidate)
    (program stmt entry : Lean.Expr) : TacticM (TSyntax `term) := do
  let check : TacticM Unit := do
    exposeGoal ctx
    SourceInput.closeWith "source call input" (pure ()) none
  CallSelection.select pool program stmt entry check "source" "source_path calls"

private def follow (hints : Array (TSyntax `term)) (reads := false)
    (contracts : Array (TSyntax `term) := #[])
    (embedding : Option (TSyntax `term) := none) (access := false) (byInput := false) : TacticM Unit :=
    withoutRecover <| focus do
  let tag ← (← getMainGoal).getTag
  let mut selected := #[]
  for hint in hints do
    let facts ← Observations.selectFacts hint
    for h in facts do
      let t ← withMainContext do instantiateMVars (← inferType h)
      if reads && t.isForall then
        selected := selected.push h
      else
        let (_, g) ← (← getMainGoal).note (← mkFreshUserName `observation) h (some t)
        replaceMainGoal [g]
  let indexed := if reads then some selected else none
  let ctx ← withMainContext SourceGuard.rules
  exposeInputs ctx
  let pool ← if byInput then localContracts contracts embedding else pure #[]
  let mut cursor := 0
  let mut inputs := #[]
  let mut blocked := false
  let mut started := false
  repeat
    let g ← getMainGoal
    let type := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
    let_expr TotalWP _ _ _ program body _ _ entry := type | break
    if body.hasMVar || entry.hasMVar then
      if !started then throwError "source_path needs a determined statement and entry state"
      blocked := true
      break
    let stmt ← g.withContext (whnf body)
    if stmt.isAppOf ``Stmt.call && (byInput || cursor < contracts.size) then
      let spec ← if byInput then
          choose ctx pool program stmt entry
        else
          let contract := contracts[cursor]!
          match embedding with
          | none => pure contract
          | some e => `(FunctionTotal.renameCalls $e $contract)
      if let some obligation ← takeCall ctx body spec then
        if byInput then
          obligation.withContext do
            throwError "could not establish the selected source input{indentExpr (← obligation.getType)}\nUse source_path calls to inspect the input."
        inputs := inputs.push obligation
      started := true
      cursor := cursor + 1
      continue
    let didStep ← Tactic.tryCatchRestore (do
      let next ← if access && (stmt.isAppOf ``Stmt.write || stmt.isAppOf ``Stmt.read) then
          accessStep ctx selected (stmt.isAppOf ``Stmt.write)
        else
          g.withContext (advance ctx indexed g stmt entry)
      replaceMainGoal [next]
      return true) fun err => do
        trace[Complexity.sourcePath] "stopped at {stmt.getAppFn}: {err.toMessageData}"
        pure false
    if !didStep then
      if !started then
        let operation := stmt.getAppFn.constName?.getD `statement
        throwError "source_path stopped at {operation}. Supply the reached test or access, or apply a source rule."
      blocked := true
      break
    started := true
    if stmt.isAppOf ``Stmt.ret then break
  unless started do throwError "source_path expects a TotalWP goal"
  if !byInput && !blocked && cursor < contracts.size then
    throwErrorAt contracts[cursor]! "no remaining call for this contract on the completed path"
  -- The caller continues in the original case, even after many nested WP rules.
  if (cursor > 0 || access) && !blocked then exposeGoal ctx
  (← getMainGoal).setTag tag
  setGoals (inputs.toList ++ (← getUnsolvedGoals))

declare_syntax_cat sourcePathMode
syntax (name := pathReads) "+reads" : sourcePathMode
syntax (name := pathAccess) "+access" : sourcePathMode

/-- Follow source statements using known observations and optional
total contracts in call order. Use `+reads` for inferred reads or
`+access` to derive stores as well. Leave the algorithm's postcondition
and any unproved helper inputs to the caller.

With `+local`, choose total contracts by the reached input. The explicit
list can supply successful evaluations and contract families with
parameters determined by the actual input. Only fully specified local
total contracts enter the search implicitly. Use the ordered mode for
ambiguous contracts or for inputs that still require guidance. -/
syntax "source_path" (ppSpace sourcePathMode)? (" +local")? (&"calls" " [" term,+ "]" (" via " term:max)?)?
  (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| source_path $[$mode:sourcePathMode]? $[+local%$loc]? $[calls [$pairs,*] $[via $embedding]?]?
      $[using [$hints,*]]?) => do
    let access := match mode with
      | some m => m.raw.isOfKind ``pathAccess
      | none => false
    follow (hints.map (·.getElems) |>.getD #[]) mode.isSome (pairs.map (·.getElems) |>.getD #[])
      embedding.join access loc.isSome

end Complexity.Language.SourcePath
