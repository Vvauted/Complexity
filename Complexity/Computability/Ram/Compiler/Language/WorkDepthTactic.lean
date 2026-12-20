/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.EntryBound
import Complexity.Computability.Ram.Compiler.Language.DepthTactic

/-!
# One source argument for two resource bounds

Introduce the actual source arguments and mathematical precondition once.
At each leaf, use the two existing structural passes with projections from
the same callee certificates. Each pass retains its own composition rules
and produces a separate comparison. A successful run is still a premise of
both bounds.
-/

namespace Ram.LanguageCompiler.WorkDepthTactic

open Lean Meta Elab Tactic

/-- Abstract independently introduced locals instead of identifying their
values. Both proofs apply one universal argument to their own binders.
A different dependent type, branch condition or hypothesis prevents
sharing. A failed attempt leaves both goals intact. -/
private def commonProof (a b : MVarId) : MetaM (Option MVarId) := observing? do
  let left := (← a.getDecl).lctx
  let right := (← b.getDecl).lctx
  let xs := left.getFVarIds
  let ys := right.getFVarIds
  unless xs.size == ys.size do failure
  let mut sharedCount := 0
  for x in xs, y in ys do
    let u := left.get! x
    let v := right.get! y
    if x == y && u.type == v.type && u.value? == v.value? then
      sharedCount := sharedCount + 1
    else
      break
  let ax := xs.extract sharedCount xs.size
  let bys := ys.extract sharedCount ys.size
  for x in ax, y in bys do
    let u := left.get! x
    let v := right.get! y
    if u.isAuxDecl || v.isAuxDecl || u.value?.isSome || v.value?.isSome then failure
  let t ← instantiateMVars (← a.getType)
  let s ← instantiateMVars (← b.getType)
  if t.hasExprMVar || s.hasExprMVar then failure
  unless t == s.replaceFVars (bys.map mkFVar) (ax.map mkFVar) do failure
  let (args, lhs) ← a.revert ax true
  let (params, rhs) ← b.revert bys true
  unless args == ax && params == bys do failure
  let l ← instantiateMVars (← lhs.getType)
  let r ← instantiateMVars (← rhs.getType)
  unless !l.hasExprMVar && l == r do failure
  rhs.assign (mkMVar lhs)
  let mut shared := lhs
  for _ in args do
    let (_, next) ← shared.intro1P
    shared := next
  return shared

/-- Share only determined proposition leaves. The work and depth
comparisons, loop contracts with unknown bounds and deferred numeric
arguments stay independent. -/
private def share (work depth : List MVarId) : MetaM (List MVarId) := do
  let mut proofs := work.toArray
  let mut pending := #[]
  for goal in depth do
    if ← goal.isAssigned then continue
    let target ← instantiateMVars (← goal.getType)
    if !target.hasExprMVar && (← goal.withContext (isProp target)) then
      for i in [:proofs.size] do
        if ← proofs[i]!.isAssigned then continue
        if let some shared ← commonProof proofs[i]! goal then
          proofs := proofs.set! i shared
          break
    unless ← goal.isAssigned do pending := pending.push goal
  return proofs.toList ++ pending.toList

/-- Infer both statement bounds from the actual rules. Use this for a
continuation whose two prices have yet to be determined by the proof. -/
def inferBounds (certs : Array (TSyntax `term))
    (select? : Option Ram.LanguageCompiler.Tactic.CallSelector := none) : TacticM Unit :=
    withoutRecover <| focus do
  evalTactic (← `(tactic| constructor))
  let cost :: depth :: rest ← getUnsolvedGoals
    | throwError "expected a work and depth bound on a source statement"
  setGoals [cost]
  if let some choose := select? then
    Ram.LanguageCompiler.Tactic.costWith fun program statement entry => do
      let c ← choose program statement entry
      `(FunctionWorkDepth.cost $c)
  else if certs.isEmpty then
    evalTactic (← `(tactic| ram_source_cost_step))
  else
    let proofs ← certs.mapM fun c => `(FunctionWorkDepth.cost $c)
    evalTactic (← `(tactic| ram_source_cost_step using [$proofs,*]))
  let first ← getUnsolvedGoals
  setGoals [depth]
  if let some choose := select? then
    Ram.LanguageCompiler.DepthTactic.depthWith fun program statement entry => do
      let c ← choose program statement entry
      `(FunctionWorkDepth.depth $c)
  else if certs.isEmpty then
    evalTactic (← `(tactic| ram_source_depth_step))
  else
    let proofs ← certs.mapM fun c => `(FunctionWorkDepth.depth $c)
    evalTactic (← `(tactic| ram_source_depth_step using [$proofs,*]))
  let leaves ← share first (← getUnsolvedGoals)
  setGoals (leaves ++ rest)
  pruneSolvedGoals

/-- Prefer the exact constructor for inferred budgets and for a work
function already exposing the initialization charge. Otherwise keep
the full allowance at this entry until we compare the inferred body. -/
def enterFunction : TacticM Unit := do
  unless ← tryTactic (withoutRecover <| evalTactic (← `(tactic| apply FunctionWorkDepth.of_stmt))) do
    evalTactic (← `(tactic| apply FunctionWorkDepth.of_entry))

/-- Introduce fresh statement prices. Charge initialization at the
function boundary only, never inside branches or continuations. -/
def prepare : TacticM Unit := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if t.isAppOf ``EntryWorkDepth then
    evalTactic (← `(tactic| apply EntryWorkDepth.of_body))
  else
    evalTactic (← `(tactic| apply StmtWorkDepth.mono))

/-- Keep mathematical leaves first, followed by the work and depth
inequalities in that order. Unsolved rule arguments remain explicit. -/
private def step (certs : Array (TSyntax `term)) : TacticM Unit := withoutRecover <| focus do
  prepare
  inferBounds certs

/-- Start a paired proof with a common heap, input and precondition.
If the work formula does not expose the two initialization instructions,
the next paired step includes them in its work comparison. -/
syntax "ram_source_bounds_intro" (" (" ident* ")")? : tactic

/-- Infer local charges from checked rules. Supply paired callee bounds
in a list. No call or loop can be justified by an absent certificate. -/
syntax "ram_source_bounds_step" (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_source_bounds_intro $[($names:ident*)]?) => focus do
      let tag ← (← getMainGoal).getTag
      enterFunction
      Ram.LanguageCompiler.Tactic.introduceArguments (names.getD #[]).toList
      (← getMainGoal).setTag tag
  | `(tactic| ram_source_bounds_step) => step #[]
  | `(tactic| ram_source_bounds_step using [$certs,*]) => step certs.getElems

end Ram.LanguageCompiler.WorkDepthTactic
