/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Pointwise
import Complexity.Language.Tactic.CallDomain
import Lean.Elab.Tactic.ElabTerm

/-!
# Select a contract at an actual call

Candidates identify a program, a function in that program and the
predicate on its arguments and heap. Clients supply the domain checker.
Only explicitly selected equations can become pointwise contracts.
A call result in the surrounding context is never an implicit contract.
An explicit family keeps its data parameters until the actual call.
-/

namespace Complexity.Language.CallSelection

open Lean Meta Elab Tactic

/-- The first four arguments of a contract are the signatures,
program, function index and input predicate. -/
structure Candidate where
  proof : Lean.Expr
  type : Lean.Expr
  program : Lean.Expr
  fn : Lean.Expr
  pre : Lean.Expr

/-- Recognize a generated source observation without unfolding the code of
the function. All coordinates, including the final heap, come from the proof. -/
private def pointwise? (proof type : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (_, lhs, rhs) := type.eq? | return none
  unless rhs.isAppOf ``Part.some do return none
  let pair := rhs.appArg!.consumeMData
  unless pair.isAppOf ``Prod.mk && pair.appFn!.appArg!.consumeMData.isAppOf ``Except.ok do
    return none
  let some call ← whnfUntil lhs ``Program.eval | return none
  let_expr Program.eval _ program fn args initial := call | return none
  return some (← mkAppOptM ``FunctionTotal.of_eval_at
    #[none, some program, some fn, some args, some initial, none, none, some proof])

private def asCandidate? (proof : Lean.Expr) (known : Lean.Expr → Bool)
    (explicit allowEquations : Bool) : MetaM (Option Candidate) := do
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then return none
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  if type.hasExprMVar || !(← isProp type) then return none
  let (proof, type) ← if explicit && allowEquations && type.isAppOf ``Eq then do
      let some spec ← pointwise? proof type | return none
      pure (spec, ← instantiateMVars (← inferType spec))
    else pure (proof, type)
  -- A local induction hypothesis can hide the certificate behind a
  -- reducible abbreviation. Never unfold an arbitrary local predicate.
  let type ← if known type then pure type else do
    let reduce := whnfHeadPred type fun e => return !(known e)
    if explicit then reduce else withReducible reduce
  unless known type do return none
  let args := type.getAppArgs
  return some ⟨proof, type, args[1]!, args[2]!, args[3]!⟩

/-- Determine the table and callee before the first call, but retain
the data binders. A family is transported once with arbitrary inputs. -/
private def listed (helper : TSyntax `term) (known : Lean.Expr → Bool)
    (allowEquations : Bool) (expected : String)
    (transport : Option (Candidate → TacticM Lean.Expr)) : TacticM Candidate := do
  let decode := fun (proof : Lean.Expr) (allow : Bool) => do
    let some c ← asCandidate? proof known true allow
      | throwErrorAt helper "{expected}"
    let some link := transport | return c
    let some imported ← asCandidate? (← link c) known true false
      | throwErrorAt helper "the transported contract still has unknown parameters"
    return imported
  let proof ← instantiateMVars (← elabTerm helper none)
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  unless type.isForall && !type.hasExprMVar && !proof.hasExprMVar do
    return ← decode proof allowEquations
  forallTelescope type fun params _ => do
    for x in params do
      if ← isProp (← inferType x) then
        throwErrorAt helper "apply the contract to its proof arguments before listing it"
    let c ← decode (mkAppN proof params) false
    if (c.program.abstract params).hasLooseBVars || (c.fn.abstract params).hasLooseBVars then
      throwErrorAt helper "supply a contract with a fixed program and callee"
    return { c with
      proof := ← mkLambdaFVars params c.proof
      type := ← mkForallFVars params c.type
      pre := ← mkLambdaFVars params c.pre }

/-- Elaborate explicit helpers once, before advancing the caller.
Only explicit proofs are transported to a new table. Local hypotheses
are already in the table of the current goal. -/
def collect (helpers : Array (TSyntax `term)) (known : Lean.Expr → Bool)
    (allowEquations : Bool) (expected : String)
    (transport : Option (Candidate → TacticM Lean.Expr) := none) :
    TacticM (Array Candidate) := withMainContext do
  let mut candidates := #[]
  for helper in helpers do
    candidates := candidates.push (← listed helper known allowEquations expected transport)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some c ← asCandidate? decl.toExpr known false false then
      candidates := candidates.push c
  return candidates

/-- A probe must never instantiate a price, change a later call's
witnesses or leak an auxiliary goal. -/
private def accepts (candidate : Candidate) (args entry : Lean.Expr)
    (check : TacticM Unit) : TacticM Bool := withoutModifyingState do
  let locals ← mkAppM ``State.locals #[entry]
  let heap ← mkAppM ``State.heap #[entry]
  let values ← mkAppM ``Args.eval #[args, locals]
  let type := mkApp2 candidate.pre values heap
  if type.hasExprMVar then return false
  let g ← mkFreshExprSyntheticOpaqueMVar type
  setGoals [g.mvarId!]
  tryTactic <| focusAndDone check

/-- Determine data parameters from the input at this entry. The type
used for matching has the reduced contract head even when the user
supplied a generated function specification. -/
private def instantiateAt (c : Candidate) (args entry : Lean.Expr) :
    TacticM (Array Candidate) := do
  unless c.type.isForall do return #[c]
  let locals ← mkAppM ``State.locals #[entry]
  let heap ← mkAppM ``State.heap #[entry]
  let values ← mkAppM ``Args.eval #[args, locals]
  let choices ← CallDomain.suggest c.type values heap
  return choices.map fun xs =>
    let type := c.type.getForallBody.instantiateRev xs
    { c with proof := (mkAppN c.proof xs).headBeta, type, pre := type.getAppArgs[3]! }

/-- Compare the parameters, including the full postcondition or both
prices. Two different proof terms can specialize to the same contract.
Comparing the arguments avoids unfolding the contract connective. -/
private def same (a b : Candidate) : MetaM Bool := withNewMCtxDepth do
  if a.type == b.type then return true
  unless a.type.getAppFn == b.type.getAppFn do return false
  for x in a.type.getAppArgs, y in b.type.getAppArgs do
    unless ← isDefEq x y do return false
  return true

/-- A single candidate still has to prove its input in the real call
rule. Test competing claims at this entry, independently of price. -/
def select (candidates : Array Candidate) (program stmt entry : Lean.Expr)
    (check : TacticM Unit) (role ordered : String) : TacticM (TSyntax `term) := withMainContext do
  let_expr Stmt.call _ _ _ fn args _ := stmt
    | throwError "expected a source call"
  let mut options := #[]
  let mut family := false
  for c in candidates do
    unless ← withNewMCtxDepth (isDefEq c.program program <&&> isDefEq c.fn fn) do continue
    if c.type.isForall then family := true
    for instanceAtCall in ← instantiateAt c args entry do
      if ← options.anyM (fun other => do same instanceAtCall other) then continue
      options := options.push instanceAtCall
  if options.isEmpty then
    if family then
      throwError "cannot determine the {role} parameters at {fn}, supply the instantiated contract"
    throwError "no {role} contract for call to {fn} in {program}"
  if options.size > 1 then
    options ← options.filterM fun c => accepts c args entry check
    if options.isEmpty then
      throwError "no {role} domain could be proved for {fn}, select one with {ordered}"
    if options.size > 1 then
      throwError "multiple applicable {role} contracts for {fn}, select one with {ordered}"
  let some picked := options[0]? | failure
  Term.exprToSyntax picked.proof

end Complexity.Language.CallSelection
