/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.CallInputs
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Language.Tactic.CallSelection
import Complexity.Language.Tactic.Observations
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchContents
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Certified
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Depth

/-!
# Run a measured body at a physical launch

`ram_execute launch using price, source` specializes a measured body or
a work and depth bound at the indicated launch. The source argument can
be a total specification, call evidence or a successful source equation.
Open fields of selected input records with `with [facts]`.

Use `ram_execute launch using certificate` when a single fold gives
`source ∧ price`. The arena form specializes any surrounding premises
and any remaining measurement premises at the same launch. Each source
and resource domain is still checked independently.

* At an arena launch, append `as out post cursor steps`. The measurement
  fixes the exit cursor and core price.
* At a preloaded launch, append `as out post steps within`. Supply
  `via cover` before `with` to reuse a checked reachable fragment
  or a full range-preservation theorem. Without a cover the tactic
  attempts to check the reachable functions.
-/

namespace Ram.LanguageCompiler.ExecuteTactic

open Lean Meta Elab Tactic

/-- Use a contents observation only at the heap in this launch. -/
private def cells (launch : Lean.Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless target.isForall do failure
  for localDecl in ← getLCtx do
    if localDecl.isImplementationDetail then continue
    unless localDecl.type.isAppOf ``Complexity.Language.Buffer.Contents do continue
    let some h ← observing? <| mkAppM ``FunctionArenaLaunch.contents_lt_wordBound
      #[launch, localDecl.toExpr] | continue
    if ← isDefEq (← inferType h) target then
      g.assign h
      replaceMainGoal []
      return
  failure

/-- Range records may combine known facts. Do not synthesize data
fields or unfold recursive predicates in search of a constructor. -/
private partial def premise (launch : Lean.Expr) (label : String)
    (seen : List Name := []) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasExprMVar || !(← isProp target) then
    throwError "supply the missing data of the {label} explicitly{indentExpr target}"
  let fallback := do
    if ← tryTactic (focusAndDone (cells launch)) then return
    evalTactic (← `(tactic| first | rfl | (simp only [Bool.false_eq_true, false_implies])))
  let close := CallInputs.closeWith label (pure ()) (some fallback)
  let some name := (← withReducible (whnf target)).getAppFn.constName? | close
  if seen.contains name || !isStructure (← getEnv) name || name == ``And then close
  else
    if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
    liftMetaTactic fun g => g.constructor { newGoals := .all }
    Ram.LanguageCompiler.Tactic.onGoals (premise launch label (name :: seen))

private def justify (launch : Lean.Expr) (g : MVarId) (label : String) : TacticM Unit := do
  if ← g.isAssigned then return
  let saved ← getGoals
  try
    setGoals [g]
    focusAndDone (premise launch label)
  finally
    setGoals saved

private def bindFact (slot fact : Lean.Expr) (label : String) : MetaM Unit := do
  let expected ← instantiateMVars (← inferType slot)
  let actual ← instantiateMVars (← inferType fact)
  unless ← isDefEq expected actual do
    throwError "{label} does not match this entry{indentExpr actual}\nexpected{indentExpr expected}"
  slot.mvarId!.assign fact

/-- Leave the measurement's depth flexible during matching. Once the
entry is fixed we can only increase depth, using an actual inequality. -/
private def instantiateBody (launch body thm : Lean.Expr) (hint : TSyntax `term) :
    TacticM Lean.Expr := do
  let (params, _, result) ← forallMetaTelescope (← inferType thm)
  let some actual ← whnfUntil (← instantiateMVars result) ``ArenaReturns
    | throwErrorAt hint "expected an ArenaReturns measurement{indentExpr result}"
  let expected ← instantiateMVars (← inferType body)
  let_expr ArenaReturns _ _ _ _ depth _ _ _ _ _ _ _ := actual
    | throwErrorAt hint "expected an ArenaReturns measurement"
  let_expr ArenaReturns _ _ _ _ available _ _ _ _ _ _ _ := expected
    | throwError "expected a returning function body"
  let atDepth := mkAppN expected.getAppFn (expected.getAppArgs.set! 4 depth)
  unless ← isDefEq atDepth actual do
    throwErrorAt hint "measurement does not match the program, entry, width, limit or cursor of this launch{indentExpr actual}\nexpected{indentExpr atDepth}"
  let depth ← instantiateMVars depth
  if depth.isMVar then
    unless ← depth.mvarId!.isReadOnly do depth.mvarId!.assign available
  let proof := mkAppN thm params
  for id in ← getMVars proof do
    if (← id.isReadOnly) || (← id.isDelayedAssigned) then
      throwErrorAt hint "supply the unresolved measurement parameter explicitly"
    justify launch id "measurement premise"
  let proof ← instantiateMVars proof
  let depth ← instantiateMVars depth
  if ← isDefEq depth available then return proof
  let le ← mkFreshExprSyntheticOpaqueMVar (← mkLE depth available)
  justify launch le.mvarId! "launch depth"
  mkAppM ``ArenaReturns.mono_depth #[proof, ← instantiateMVars le]

/-- Keep the exact entry as a precondition when the caller supplies
a pointwise result rather than an input-indexed specification. -/
private def specification (source : Lean.Expr) (hint : TSyntax `term) : TacticM Lean.Expr := do
  let h ← instantiateMVars source
  if h.hasMVar then throwErrorAt hint "supply a fully specified source contract or execution"
  let type ← instantiateMVars (← inferType h)
  if (← whnfUntil type ``Complexity.Language.CallEvidence).isSome then
    return ← mkAppM ``Complexity.Language.CallEvidence.total #[h]
  if let some point ← Complexity.Language.CallSelection.pointwise? h type then return point
  unless (← whnfUntil type ``Complexity.Language.FunctionTotal).isSome do
    throwErrorAt hint "expected a total specification, call evidence or a successful evaluation with its heap"
  return h

/-- Project the same specialization twice. In particular an arena proof's
word width and initial cursor are inferred from the measurement before
we require the source proof to be fully determined. -/
private def parts (proof : Lean.Expr) (hint : TSyntax `term) (source : Option (TSyntax `term)) :
    TacticM (Lean.Expr × Lean.Expr) := do
  if let some term := source then return (proof, ← elabTerm term none)
  let (params, _, result) ← forallMetaTelescope (← inferType proof)
  unless (← whnfUntil result ``And).isSome do
    throwErrorAt hint "expected a certificate proving source ∧ resources, or use 'using price, source'"
  let shared := mkAppN proof params
  return (← mkAppM ``And.right #[shared], ← mkAppM ``And.left #[shared])

private def arena (launch : Lean.Expr) (measured : TSyntax `term)
    (total : Option (TSyntax `term)) :
    TacticM Lean.Expr := do
  let run := mkConst ``ArenaReturns.execute_certified
  let (slots, _, _) ← forallMetaTelescope (← inferType run)
  let #[body, spec, entry, input] := slots.extract (slots.size - 4) slots.size
    | throwError "unexpected execution theorem"
  bindFact entry launch "launch"
  let thm ← elabTermForApply measured (mayPostpone := false)
  let (price, source) ← parts thm measured total
  bindFact body (← instantiateBody launch body price measured) "measured return"
  bindFact spec (← specification source (total.getD measured)) "source specification"
  justify launch input.mvarId! "source precondition"
  instantiateMVars (mkAppN run slots)

/-- Run the reachability check at the function selected by the launch.
A whole-table proof may be stronger than what this invocation needs. -/
private def cover (slot : Lean.Expr) (hint : Option (TSyntax `term)) : TacticM Unit := do
  let saved ← getGoals
  try
    -- This premise is an autoParam in the public theorem. The structural
    -- range checker expects the actual closure predicate at the head.
    let goal := slot.mvarId!
    let some expected ← whnfUntil (← instantiateMVars (← goal.getType)) ``RangeClosedAt
      | throwError "expected a range-closed fragment for this launch"
    setGoals [← goal.replaceTargetDefEq expected]
    if let some supplied := hint then
      focusAndDone <| evalTactic (← `(tactic|
        first | exact $supplied | exact RangeClosedAt.of_all $supplied))
    else
      focusAndDone <| evalTactic (← `(tactic| first | assumption | ram_source_ranges_at))
  finally
    setGoals saved

private def preloaded (launch : Lean.Expr) (measured : TSyntax `term) (total : Option (TSyntax `term))
    (viaTerm : Option (TSyntax `term)) : TacticM Lean.Expr := do
  let run := mkConst ``FunctionWorkDepth.execute_covered_within
  let (slots, _, _) ← forallMetaTelescope (← inferType run)
  let #[entry, spec, input, resource, ranges, depth] := slots.extract (slots.size - 6) slots.size
    | throwError "unexpected work and depth execution theorem"
  let some pair ← slots.findM? (fun arg => do
      pure ((← inferType arg).isAppOf ``FunctionWorkDepth))
    | throwError "missing work and depth premise"
  bindFact entry launch "launch"
  let thm ← instantiateMVars (← elabTerm measured none)
  if thm.hasMVar then throwErrorAt measured "supply the parameters of the work and depth bound"
  let (price, source) ← parts thm measured total
  let price ← if (← whnfUntil (← inferType price) ``FunctionBudget).isSome then
      mkAppM ``FunctionBudget.property #[price]
    else pure price
  bindFact pair price "work and depth bound"
  bindFact spec (← specification source (total.getD measured)) "source specification"
  justify launch input.mvarId! "source precondition"
  justify launch resource.mvarId! "work and depth precondition"
  justify launch depth.mvarId! "launch depth"
  cover ranges viaTerm
  instantiateMVars (mkAppN run slots)

/-- Keep the range projections out of the author's continuation. Build a
proof for an independently inferred proposition, without using the final
goal to instantiate the core cost or to select a different execution. -/
private def execution (start measured : TSyntax `term) (total : Option (TSyntax `term))
    (viaTerm : Option (TSyntax `term)) (facts : Array (TSyntax `term)) :
    TacticM Lean.Expr := withNewMCtxDepth do
  let saved ← getGoals
  let result ← mkFreshExprMVar (mkSort .zero)
  let proof ← mkFreshExprSyntheticOpaqueMVar result
  try
    setGoals [proof.mvarId!]
    let launch ← instantiateMVars (← elabTerm start none)
    if launch.hasMVar then throwErrorAt start "supply the parameters of the launch"
    let type ← instantiateMVars (← inferType launch)
    let isArena := (← whnfUntil type ``FunctionArenaLaunch).isSome
    if isArena then
      if viaTerm.isSome then throwError "an arena measurement already includes its own range proof"
      ArgumentTactic.exposeRanges (← `(FunctionArenaLaunch.arguments $start))
      for h in [← mkAppM ``FunctionArenaLaunch.two_lt_wordBound #[launch],
          ← mkAppM ``FunctionArenaLaunch.positive #[launch],
          ← mkAppM ``ArenaRep.cursor_le #[← mkAppM ``FunctionArenaLaunch.arena #[launch]]] do
        let (_, g) ← (← getMainGoal).note (← mkFreshUserName `launchRange) h
        replaceMainGoal [g]
    else
      unless (← whnfUntil type ``FunctionLaunch).isSome do
        throwErrorAt start "expected a FunctionArenaLaunch or FunctionLaunch"
      ArgumentTactic.exposeRanges (← `(FunctionLaunch.arguments $start))
    for f in facts do Complexity.Language.Observations.exposeFacts f
    withMainContext do
      let h ← if isArena then arena launch measured total
        else preloaded launch measured total viaTerm
      if h.hasMVar then throwError "supply the remaining parameters of the execution explicitly"
      unless ← isDefEq result (← inferType h) do
        throwError "execution result depends on an intermediate range proof"
      (← getMainGoal).assign h
    let h ← instantiateMVars proof
    if h.hasMVar then throwError "unresolved launch premise"
    return h
  finally
    setGoals saved

/-- Publish a measured invocation, optionally opening its four results. -/
syntax "ram_execute " term " using " term (", " term)? (&"via" term:max)?
  (" with " "[" term,+ "]")? (" as " ident ident ident ident)? : tactic

elab_rules : tactic
  | `(tactic| ram_execute $start using $measured $[, $total]? $[via $range]?
      $[with [$facts,*]]? $[as $out $post $same $paid]?) =>
    withoutRecover <| focus <| withMainContext do
      let h ← execution start measured total range (facts.map (·.getElems) |>.getD #[])
      let g ← getMainGoal
      if let some out := out then
        let name ← mkFreshUserName `invocation
        let (_, next) ← g.note name h
        replaceMainGoal [next]
        let id := mkIdent name
        evalTactic (← `(tactic| rcases $id:ident with
          ⟨$out:ident, $(post.get!):ident, $(same.get!):ident, $(paid.get!):ident⟩))
      else
        let type ← inferType h
        unless ← isDefEq type (← g.getType) do
          throwError "the launch yields{indentExpr type}\nsupply four names after 'as' to reason about this execution"
        g.assign h
        replaceMainGoal []

end Ram.LanguageCompiler.ExecuteTactic
