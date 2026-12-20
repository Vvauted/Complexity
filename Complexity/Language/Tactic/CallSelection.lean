/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Pointwise
import Lean.Elab.Tactic.ElabTerm

/-!
# Select a contract at an actual call

Candidates identify a program, a function in that program and the
predicate on its arguments and heap. Clients supply the domain checker.
Only explicitly selected equations can become pointwise contracts.
A call result in the surrounding context is never an implicit contract.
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

/-- Elaborate explicit helpers once, before advancing the caller.
Only explicit proofs are transported to a new table. Local hypotheses
are already in the table of the current goal. -/
def collect (helpers : Array (TSyntax `term)) (known : Lean.Expr → Bool)
    (allowEquations : Bool) (expected : String)
    (transport : Option (Candidate → TacticM Lean.Expr) := none) :
    TacticM (Array Candidate) := withMainContext do
  let mut candidates := #[]
  for helper in helpers do
    let some c ← asCandidate? (← elabTerm helper none) known true allowEquations
      | throwErrorAt helper "{expected}"
    if let some link := transport then
      let some imported ← asCandidate? (← link c) known true false
        | throwErrorAt helper "the transported contract still has unknown parameters"
      candidates := candidates.push imported
    else
      candidates := candidates.push c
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

/-- A single candidate still has to prove its input in the real call
rule. Test competing claims at this entry, independently of price. -/
def select (candidates : Array Candidate) (program stmt entry : Lean.Expr)
    (check : TacticM Unit) (role ordered : String) : TacticM (TSyntax `term) := withMainContext do
  let_expr Stmt.call _ _ _ fn args _ := stmt
    | throwError "expected a source call"
  let mut options := #[]
  for c in candidates do
    unless ← withNewMCtxDepth (isDefEq c.program program <&&> isDefEq c.fn fn) do continue
    if options.any (fun (o : Candidate) => o.type == c.type) then continue
    options := options.push c
  if options.isEmpty then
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
