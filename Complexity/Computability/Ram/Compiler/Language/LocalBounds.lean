/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallInputs

/-!
# Choose a paired resource theorem at the reached call

`ram_source_bounds +local` considers determined local `FunctionWorkDepth`
proofs and optional explicit helpers. It checks the current program and
function. If several different domains match, it tests the preconditions
at the actual call before choosing. Use explicit `ram_source_bounds using`
when more than one contract applies or a mathematical input needs guidance.
-/

namespace Ram.LanguageCompiler.LocalBounds

open Lean Meta Elab Tactic

private structure Candidate where
  proof : Lean.Expr
  type : Lean.Expr
  program : Lean.Expr
  fn : Lean.Expr
  pre : Lean.Expr

private def candidate? (proof : Lean.Expr) (both explicit : Bool) : MetaM (Option Candidate) := do
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then return none
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  if type.hasExprMVar || !(← isProp type) then return none
  let known := fun (e : Lean.Expr) =>
    e.isAppOfArity ``FunctionWorkDepth 6 ||
      (both && e.isAppOfArity ``Complexity.Language.FunctionTotal 5)
  -- A named induction motive can hide the certificate. Stop reducing at
  -- the contract itself. Do not expand unrelated local definitions.
  let type ← if known type then pure type else do
    let reduce := whnfHeadPred type fun e => return !(known e)
    if explicit then reduce else withReducible reduce
  unless known type do return none
  let args := type.getAppArgs
  return some ⟨proof, type, args[1]!, args[2]!, args[3]!⟩

/-- Elaborate helpers before splitting. A misspelled helper is never
silently skipped because a different candidate happens to work. -/
private def collect (helpers : Array (TSyntax `term)) (both := false)
    (viaTable : Option (TSyntax `term) := none) : TacticM (Array Candidate) :=
    withMainContext do
  let mut candidates := #[]
  for helper in helpers do
    let some c ← candidate? (← elabTerm helper none) both true
      | if both then
          throwErrorAt helper "expected a determined FunctionWorkDepth or FunctionTotal proof"
        else throwErrorAt helper "expected a determined FunctionWorkDepth proof"
    if let some bridge := viaTable then
      let proof ← Term.exprToSyntax c.proof
      let linked ← if c.type.isAppOf ``FunctionWorkDepth then
          `(ram_source_imported% (FunctionWorkDepth.renameCalls $bridge $proof))
        else
          `(ram_source_imported% (Complexity.Language.FunctionTotal.renameCalls $bridge $proof))
      let some imported ← candidate? (← elabTerm linked none) true true
        | throwErrorAt helper "the transported contract still has unknown parameters"
      candidates := candidates.push imported
    else
      candidates := candidates.push c
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some c ← candidate? decl.toExpr both false then
      candidates := candidates.push c
  return candidates

/-- Test an actual input in isolation. A probe must never instantiate
a bound, change a later call's witnesses or leak an auxiliary goal. -/
private def accepts (candidate : Candidate) (args entry : Lean.Expr) : TacticM Bool :=
    withoutModifyingState do
  let locals ← mkAppM ``Complexity.Language.State.locals #[entry]
  let heap ← mkAppM ``Complexity.Language.State.heap #[entry]
  let values ← mkAppM ``Complexity.Language.Args.eval #[args, locals]
  let type := mkApp2 candidate.pre values heap
  if type.hasExprMVar then return false
  let g ← mkFreshExprSyntheticOpaqueMVar type
  setGoals [g.mvarId!]
  tryTactic <| focusAndDone do
    Ram.LanguageCompiler.Tactic.normalizeValues
    Ram.LanguageCompiler.Tactic.onGoals (evalTactic (← `(tactic| ram_call_input)))

private def choose (candidates : Array Candidate) (program stmt entry : Lean.Expr)
    (total := false) (chain := false) : TacticM (TSyntax `term) := withMainContext do
  let_expr Complexity.Language.Stmt.call _ _ _ fn args _ := stmt
    | throwError "expected a source call"
  let mut options := #[]
  for c in candidates do
    if c.type.isAppOf ``Complexity.Language.FunctionTotal != total then continue
    unless ← withNewMCtxDepth (isDefEq c.program program <&&> isDefEq c.fn fn) do continue
    if options.any (fun (o : Candidate) => o.type == c.type) then continue
    options := options.push c
  let role := if total then "source" else "resource"
  if options.isEmpty then
    unless chain do throwError "no paired resource proof for call to {fn} in {program}"
    throwError "no {role} contract for call to {fn} in {program}"
  if options.size > 1 then
    options ← options.filterM fun c => accepts c args entry
    if options.isEmpty then
      unless chain do
        throwError "no competing domain could be proved for {fn}, select one with ram_source_bounds using"
      throwError "no {role} domain could be proved for {fn}, select one with ram_source_calls using"
    if options.size > 1 then
      unless chain do
        throwError "multiple applicable resource proofs for {fn}, select one with ram_source_bounds using"
      throwError "multiple applicable {role} contracts for {fn}, select one with ram_source_calls using"
  let some picked := options[0]? | failure
  Term.exprToSyntax picked.proof

/-- Select both contracts at the actual call. Transport explicitly
supplied helpers once. Local hypotheses already belong to the caller.
A single candidate still has to prove its domain in the real call rule. -/
def pairSelector (helpers : Array (TSyntax `term)) (viaTable : Option (TSyntax `term)) :
    TacticM (Lean.Expr → Lean.Expr → Lean.Expr → TacticM (TSyntax `term × TSyntax `term)) := do
  let candidates ← collect helpers true viaTable
  return fun program stmt entry => do
    let bound ← choose candidates program stmt entry false true
    let total ← choose candidates program stmt entry true true
    return (bound, total)

private def step (helpers hints : Array (TSyntax `term)) : TacticM Unit :=
    withoutRecover <| focus do
  let candidates ← collect helpers
  evalTactic (← `(tactic| apply StmtWorkDepth.mono))
  WorkDepthTactic.inferBounds #[] (some fun p s e => choose candidates p s e)
  Ram.LanguageCompiler.Tactic.onGoals do
    unless ← tryTactic (BoundArithmetic.close hints) do
      discard <| tryTactic (evalTactic (← `(tactic| ram_call_input)))

/-- Select paired local evidence per call, leaving unresolved inputs
and numerical comparisons as goals. For postcondition-dependent chains
use `ram_source_calls` with the corresponding source contracts. -/
syntax "ram_source_bounds" " +local" (" using " "[" term,+ "]")?
  (" simp " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_source_bounds +local $[using [$helpers,*]]? $[simp [$hints,*]]?) =>
    step (helpers.map (·.getElems) |>.getD #[]) (hints.map (·.getElems) |>.getD #[])

end Ram.LanguageCompiler.LocalBounds
