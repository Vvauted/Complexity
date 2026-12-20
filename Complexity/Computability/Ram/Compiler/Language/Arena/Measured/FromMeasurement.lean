/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WitnessWidth
import Complexity.Computability.Ram.Compiler.Language.CallInputs
import Lean.Meta.Tactic.Constructor

/-!
# Use an existing measurement at a source entry

`ram_from_measurement using rule` applies a measured return to a conditional
statement bound or to a function bound with an exact input. Specify data
parameters that the statement and its entry do not determine.

The rule may quantify over a width, limit and cursor. For the local
measurement the tactic can witness a common width for scalar bounds and
finite indexed families. A fixed width stays fixed. All proof arguments
must be established. The tactic does not apply to physical launch goals.
-/

namespace Ram.LanguageCompiler.FromMeasurement

open Lean Meta Elab Tactic

/-- A leaf justified at any width at least as large as `threshold`. -/
private structure Requirement where
  goal : MVarId
  threshold : Lean.Expr
  rule : Name
  arguments : Array Lean.Expr

/-- Split only records of proofs. Keep other predicates and the original
data intact. The record name guard bounds search under nested structures. -/
private partial def leaves (g : MVarId) (width : Lean.Expr) (seen : List Name := []) :
    MetaM (Array MVarId) := do
  let type ← instantiateMVars (← g.getType)
  unless ← isProp type do
    throwError "supply the missing measurement data explicitly{indentExpr type}"
  if !width.isMVar || !(← getMVars type).contains width.mvarId! then return #[g]
  let head ← withReducible (whnf type)
  let some name := head.getAppFn.constName? | return #[g]
  let conj := name == ``And
  unless conj || (!seen.contains name && isStructure (← getEnv) name) do return #[g]
  let fields ← g.constructor { newGoals := .all }
  let mut result := #[]
  for field in fields do
    result := result ++ (← leaves field width (if conj then seen else name :: seen))
  return result

/-- Identify a word bound without using conversion to choose its width. -/
private def bound? (type limit : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  let type := type.consumeMData.headBeta.consumeMData
  let strict := type.isAppOfArity ``LT.lt 4
  unless strict || type.isAppOfArity ``LE.le 4 do return none
  let args := type.getAppArgs
  unless args[0]!.isConstOf ``Nat && !args[2]!.hasExprMVar do return none
  unless ← withNewMCtxDepth (withReducible (isDefEq args[3]! limit)) do return none
  return some (args[2]!, strict)

/-- The index proof can occur in the value itself, as in an indexed read.
The family length must be independent of both binders and the witness. -/
private def requirement? (g : MVarId) (limit : Lean.Expr) : MetaM (Option Requirement) := do
  let type ← instantiateMVars (← g.getType)
  if let some (v, strict) ← bound? type limit then
    let rule := if strict then ``WitnessWidth.scalar_lt else ``WitnessWidth.scalar_le
    return some ⟨g, v, rule, #[v]⟩
  unless type.isForall && type.bindingDomain!.isConstOf ``Nat do return none
  forallBoundedTelescope type (some 2) fun vars body => do
    unless vars.size == 2 do return none
    let range := (← inferType vars[1]!).consumeMData
    unless range.isAppOfArity ``LT.lt 4 && range.appFn!.appArg! == vars[0]! do return none
    let n := range.appArg!
    if n.hasExprMVar || n.containsFVar vars[0]!.fvarId! then return none
    let some (v, strict) ← bound? body limit | return none
    let f ← mkLambdaFVars vars v
    let maximum ← mkAppM ``WitnessWidth.maximum #[n, f]
    let rule := if strict then ``WitnessWidth.all_lt else ``WitnessWidth.all_le
    return some ⟨g, maximum, rule, #[n, f]⟩

/-- Construct a balanced maximum and the individual inclusions. No
inequality solver has to rediscover which term occurs in which field. -/
private partial def cover (values : Array Lean.Expr) :
    MetaM (Lean.Expr × Array Lean.Expr) := do
  if values.isEmpty then return (mkNatLit 1, #[])
  if values.size == 1 then
    return (values[0]!, #[← mkAppM ``Nat.le_refl #[values[0]!]])
  let mid := values.size / 2
  let (x, xs) ← cover (values.extract 0 mid)
  let (y, ys) ← cover (values.extract mid values.size)
  let left ← mkAppM ``Nat.le_max_left #[x, y]
  let right ← mkAppM ``Nat.le_max_right #[x, y]
  let upper := (← inferType left).appArg!
  let xs ← xs.mapM fun h => mkAppM ``Nat.le_trans #[h, left]
  let ys ← ys.mapM fun h => mkAppM ``Nat.le_trans #[h, right]
  return (upper, xs ++ ys)

/-- Instantiate only auxiliary measurement coordinates. At a concrete
width every bound goes to the ordinary solver at that exact width. -/
private def finish (rule : Lean.Expr) (width : Lean.Expr)
    (positions : Array Lean.Expr) : TacticM Unit := do
  -- Never fill a hole owned by the caller. Only the proof application
  -- elaborated at this fresh metavariable depth can provide witnesses.
  for id in ← getMVars rule do
    if (← id.isReadOnly) || (← id.isDelayedAssigned) then
      throwError "supply the unresolved parameter of the measurement explicitly"
  for pos in positions do
    let pos ← instantiateMVars pos
    if pos.isMVar && pos != width then
      pos.mvarId!.assign (mkNatLit 0)
  let width ← instantiateMVars width
  if width.hasExprMVar && !width.isMVar then
    throwError "specify the measurement width{indentExpr width}"
  let limit ← mkAppM ``HPow.hPow #[mkNatLit 2, width]
  let mut requests := #[]
  let mut rest := #[]
  for id in ← getMVars rule do
    if (← id.isAssigned) || mkMVar id == width then continue
    for leaf in ← leaves id width do
      if width.isMVar then
        if let some request ← requirement? leaf limit then
          requests := requests.push request
          continue
      rest := rest.push leaf
  if width.isMVar then
    let (w, proofs) ← cover (requests.map (·.threshold))
    width.mvarId!.assign w
    for req in requests, proof in proofs do
      let h ← mkAppM req.rule (req.arguments.push proof)
      unless ← isDefEq (← inferType h) (← req.goal.getType) do
        throwError "could not justify width requirement{indentExpr (← req.goal.getType)}"
      req.goal.assign h
  let old ← getGoals
  try
    for id in rest do
      if ← id.isAssigned then continue
      setGoals [id]
      CallInputs.closeWith "measurement premise" (pure ()) none
  finally
    setGoals old

/-- Match the statement before attempting any side conditions. Restrict
unification to variables introduced while elaborating the supplied rule. -/
private def project (hint : TSyntax `term) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then
    throwError "the statement entry, work and depth must be determined"
  let proof ← withNewMCtxDepth do
    let thm ← elabTermForApply hint
    let (args, _, conclusion) ← forallMetaTelescope (← inferType thm)
    let some t ← whnfUntil (← instantiateMVars conclusion) ``ArenaReturns
      | throwErrorAt hint "expected a measured return{indentExpr conclusion}"
    let_expr ArenaReturns _ _ width lim _ _ _ _ _ cursor last _ := t
      | throwErrorAt hint "expected an ArenaReturns proof"
    let rule := mkAppN thm args
    let paired ← mkAppM ``ArenaReturns.workDepth #[rule]
    let conclusion ← inferType paired
    unless ← isDefEq conclusion target do
      throwErrorAt hint "measurement does not match the statement, entry, work or depth{indentExpr conclusion}\nexpected{indentExpr target}"
    finish rule (← instantiateMVars width) #[lim, cursor, last]
    let proof ← instantiateMVars paired
    if proof.hasMVar then throwErrorAt hint "supply the remaining measurement parameters explicitly"
    return proof
  goal.assign proof
  replaceMainGoal []

/-- Project a measured body onto the identical source obligation.
For an exact function entry, account for initialization once. -/
elab "ram_from_measurement" " using " hint:term : tactic => withoutRecover <| focus <| withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasExprMVar then
    throwError "the function or statement bound must be determined"
  if (← whnfUntil target ``FunctionWorkDepth).isSome then
    evalTactic (← `(tactic| apply FunctionWorkDepth.of_stmt))
    liftMetaTactic fun g => do
      let some body ← observing? (Complexity.Language.SourceContract.enter g true)
        | throwError "expected an exact function input. Introduce the arguments and use ram_from_measurement on the statement."
      return [body]
  else unless (← whnfUntil target ``StmtWorkDepth).isSome do
    throwError "expected StmtWorkDepth or FunctionWorkDepth at an exact input"
  project hint

end Ram.LanguageCompiler.FromMeasurement
