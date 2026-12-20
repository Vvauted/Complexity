/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic
import Complexity.Computability.Ram.Compiler.Language.CallPrefix
import Complexity.Computability.Ram.Compiler.Language.WorkDepthCalls
import Complexity.Computability.Ram.Compiler.Language.Linking.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.Linking.Tactic
import Complexity.Language.Tactic.Input

/-!
# Precondition proofs along a source call path

`ram_call_input` closes one determined proposition from local facts. Project
the current arguments and conjunctions, then reuse arithmetic, actual read
evidence and supplied frames. Missing facts cause the whole attempt to fail.

`ram_source_calls using [(resource, spec), ...]` uses one pair of contracts
at each successive call. Each continuation runs at the actual returned heap.
On a paired work and depth goal the calls may have local work between
them. Supply a successful observation, or current contents and a
justified range, for each accessed cell. Tests need evidence at
the state where they are reached. The final continuation is priced
by the structural rules.
For functions imported from one table add `via embedding` to the whole chain.
Unsolved mathematical premises stay visible. Stop at a choice
of continuations and use the individual `ram_source_call` rule there.
-/

namespace Ram.LanguageCompiler.CallInputs

open Lean Meta Elab Tactic

private def structural (type : Lean.Expr) : Bool :=
  type.isAppOf ``RealizationWP || type.isAppOf ``StmtCostBound || type.isAppOf ``StmtWorkDepth

/-- Use the source input prover and the extra compiled guard rules.
Structural goals are handled only by the resource driver. -/
def closeWith (label : String) (prepare : TacticM Unit)
    (extra : Option (TacticM Unit)) : TacticM Unit :=
  Complexity.Language.SourceInput.closeWith label prepare extra
    (some Ram.LanguageCompiler.Tactic.closeBranchGuard) structural

private def close : TacticM Unit :=
  closeWith "source call precondition" (pure ()) none

/-- Prove one supplied contract's input. The entire goal is left to the
caller if any premise needs additional mathematical or heap evidence. -/
elab "ram_call_input" : tactic => close

/-- Expose only the actual returned value, heap and postcondition in
the continuation of a paired rule. Leave arbitrary quantified preconditions
to the author. -/
private def openPost : TacticM Unit := withMainContext do
  let type ← instantiateMVars (← getMainTarget)
  let premise ← isProp type
  if type.isForall && (← forallTelescope type fun _ t => pure (t.isAppOf ``StmtWorkDepth)) then
    let ctx ← Complexity.Language.SourceGuard.rules
    liftMetaTactic fun g => return [← Complexity.Language.SourceContract.enter g
      (prepare := Complexity.Language.SourcePath.prepareFact ctx)]
  if premise then Ram.LanguageCompiler.Tactic.normalizeValues

/-- Apply an already selected pair at the reached prefix. Open the
actual postcondition only in its continuation. -/
def applyPair (stmt : Lean.Expr) (resource specification : TSyntax `term) : TacticM Unit := focus do
  if stmt.isAppOf ``Complexity.Language.Stmt.call then
    evalTactic (← `(tactic| apply StmtWorkDepth.call_of_spec $resource $specification))
  else if stmt.isAppOf ``Complexity.Language.Stmt.seq then
    evalTactic (← `(tactic| apply StmtWorkDepth.call_seq_uniform $resource $specification))
  else
    throwError "expected a value-binding or discarded-result call"
  Ram.LanguageCompiler.Tactic.onGoals openPost

private def pairedCall (resource specification : TSyntax `term) : TacticM Unit := focus do
  applyPair (← CallPrefix.reach) resource specification

/-- A final straight-line continuation sets its prices by the ordinary
statement rules. The two comparisons belong to the enclosing call chain. -/
def finishChain : TacticM Unit := do
  Ram.LanguageCompiler.Tactic.onGoals do
    let type ← instantiateMVars (← getMainTarget)
    if type.isAppOf ``StmtWorkDepth then
      WorkDepthTactic.inferBounds #[]
      Ram.LanguageCompiler.Tactic.onGoals do
        discard <| tryTactic close
  Ram.LanguageCompiler.Tactic.onGoals do
    discard <| tryTactic (evalTactic (← `(tactic| ram_bound)))

private def sourceCalls (pairs : Array (TSyntax `term))
    (embedding : Option (TSyntax `term)) : TacticM Unit :=
    withoutRecover <| focus do
  let initial := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  let paired := initial.isAppOf ``StmtWorkDepth || initial.isAppOf ``EntryWorkDepth
  if paired then
    WorkDepthTactic.prepare
    Complexity.Language.SourceInput.unpack
  for pair in pairs do
    let `(term| ($resource, $specification)) := pair
      | throwErrorAt pair "expected (resource, specification)"
    let mut next := none
    for g in ← getUnsolvedGoals do
      let type := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
      if structural type then
        if next.isSome then
          throwErrorAt pair "multiple continuations. Select a branch before applying a call"
        next := some g
    let some selected := next
      | throwErrorAt pair "no remaining source call for these contracts"
    Ram.LanguageCompiler.Tactic.onGoals do
      if (← getMainGoal) == selected then
        match paired, embedding with
        | true, none => pairedCall resource specification
        | true, some bridge =>
          let r ← `(ram_source_imported% (FunctionWorkDepth.renameCalls $bridge $resource))
          let s ← `(ram_source_imported%
            (Complexity.Language.FunctionTotal.renameCalls $bridge $specification))
          pairedCall r s
        | false, none =>
          evalTactic (← `(tactic| ram_source_call using $resource, $specification))
        | false, some bridge =>
          evalTactic (← `(tactic| ram_source_call using ($resource), ($specification) via $bridge))
        Ram.LanguageCompiler.Tactic.onGoals do
          discard <| tryTactic close
  if paired then finishChain

/-- Compose explicitly selected source call contracts, in execution order.
An unresolved input remains a goal at the heap where the call takes place. -/
syntax "ram_source_calls" " using " "[" term,+ "]" (" via " term:max)? : tactic

elab_rules : tactic
  | `(tactic| ram_source_calls using [$pairs,*] $[via $embedding]?) =>
    sourceCalls pairs.getElems embedding

end Ram.LanguageCompiler.CallInputs
