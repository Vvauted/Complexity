/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Lean.Elab.Tactic.ElabTerm

/-!
# Selected proof observations

Expose a single layer of evidence to an arbitrary tactic. Selection is
explicit. Only the current goal and its descendants receive local facts.
-/

namespace Complexity.Language.Observations

open Lean Meta Elab Tactic

/-- Select a proof and its immediate proof fields, or the proof fields of a
selected data record. The proof-only mode preserves the original
`heap_frame using` interface, including its syntactic record lookup. -/
def selectFacts (hint : TSyntax `term) (proofOnly := false) : TacticM (Array Lean.Expr) :=
    withMainContext do
  let value ← elabTerm hint none
  let type ← instantiateMVars (← inferType value)
  if !proofOnly && (value.hasExprMVar || type.hasExprMVar) then
    throwErrorAt hint "observation has unresolved holes"
  let proof ← isProp type
  if proofOnly && !proof then
    throwErrorAt hint "expected a proof or a record of proofs"
  let mut facts := if proof then #[value] else #[]
  let head ← if proofOnly then pure type else whnf type
  if let some name := head.getAppFn.constName? then
    if isStructure (← getEnv) name then
      for field in getStructureFields (← getEnv) name do
        let fact ← mkProjection value field
        if ← isProp (← inferType fact) then
          facts := facts.push fact
  if facts.isEmpty then
    throwErrorAt hint "expected a proof or a record with immediate proof fields"
  return facts

/-- Add the requested evidence to the current goal. -/
def exposeFacts (hint : TSyntax `term) (proofOnly := false) : TacticM Unit :=
    withMainContext do
  let facts ← selectFacts hint proofOnly
  let stem := if proofOnly then `frameFact else `observation
  for fact in facts do
    let (_, next) ← (← getMainGoal).note (← mkFreshUserName stem) fact
    replaceMainGoal [next]

/-- Run a tactic with facts from explicitly selected terms. Choose a
nested field explicitly to expose the evidence inside that field. -/
elab "with_observations" " [" hints:term,+ "]" " => " body:tacticSeq : tactic =>
    withoutRecover <| focus do
  for hint in hints.getElems do exposeFacts hint
  evalTactic body

end Complexity.Language.Observations
