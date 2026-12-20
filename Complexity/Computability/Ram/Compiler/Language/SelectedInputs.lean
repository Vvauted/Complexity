/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallInputs

/-!
# Reuse nested evidence at the current call

`ram_call_input using [entry]` uses the ordinary input solver. For an
unproved leaf it can also follow conjunctions and proof fields of the
selected input. This works when a source specification packages a
representation inside a stronger validity proof. The target fixes the
coordinates, including the heap. No unknown argument is inferred.

Selection does not unpack existentials or apply implications. It does
not compute values of the algorithm's model. Rewrite a model equation
explicitly when the requested observation uses different notation.
-/

namespace Ram.LanguageCompiler.SelectedInputs

open Lean Meta Elab Tactic

/-- Search the proof fields of a selected record. Stop at the first
occurrence of a repeated record type on a path. Conjunctions keep
their ordinary tree structure and do not count as records. -/
private partial def lookup (target proof : Lean.Expr) (seen : List Name := []) :
    MetaM (Option Lean.Expr) := do
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  if type.hasMVar || !(← isProp type) then return none
  -- A generated argument tuple may still hide the same view under
  -- projections. Use conversion at matching predicate heads, never
  -- to choose a value for an unresolved argument.
  if type.getAppFn == target.getAppFn then
    if ← withNewMCtxDepth (isDefEq type target) then return some proof
  else if ← withReducible (isDefEq type target) then return some proof
  let head ← withReducible (whnf type)
  if head.isAppOf ``And then
    for (child, _) in ← Complexity.Language.Observations.conjuncts proof head do
      if let some h ← lookup target child seen then return some h
    return none
  let some name := head.getAppFn.constName? | return none
  if seen.contains name || !(isStructure (← getEnv) name) then return none
  for field in getStructureFields (← getEnv) name do
    let child ← mkProjection proof field
    if let some h ← lookup target child (name :: seen) then return some h
  return none

/-- Only the selected projections can close the residual target. Keep
all derived observations local to the proof of this input. -/
private def leaf (roots : Array Lean.Expr) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasMVar then failure
  for root in roots do
    if let some h ← withNewMCtxDepth <| lookup target root then
      (← getMainGoal).assign h
      replaceMainGoal []
      return
  failure

/-- Try exact proof fields from explicitly selected observations on
a missing component of a call input. The named terms must be determined. -/
elab "ram_call_input" " using " "[" hints:term,+ "]" : tactic => withoutRecover do
  let roots ← hints.getElems.mapM fun hint => Complexity.Language.Observations.selectFacts hint
  CallInputs.closeWith "source call precondition" (pure ()) (some (leaf roots.flatten))

end Ram.LanguageCompiler.SelectedInputs
