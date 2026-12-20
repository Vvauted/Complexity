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

private def candidate? (proof : Lean.Expr) : MetaM (Option Candidate) := do
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then return none
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  if type.hasExprMVar then return none
  let_expr FunctionWorkDepth _ program fn pre _ _ := type | return none
  return some ⟨proof, type, program, fn, pre⟩

/-- Elaborate helpers before splitting. A misspelled helper is never
silently skipped because a different candidate happens to work. -/
private def collect (helpers : Array (TSyntax `term)) : TacticM (Array Candidate) :=
    withMainContext do
  let mut candidates := #[]
  for helper in helpers do
    let some c ← candidate? (← elabTerm helper none)
      | throwErrorAt helper "expected a determined FunctionWorkDepth proof"
    candidates := candidates.push c
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some c ← candidate? decl.toExpr then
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

private def choose (candidates : Array Candidate) (program stmt entry : Lean.Expr) :
    TacticM (TSyntax `term) := withMainContext do
  let_expr Complexity.Language.Stmt.call _ _ _ fn args _ := stmt
    | throwError "expected a source call"
  let mut options := #[]
  for c in candidates do
    unless ← withNewMCtxDepth (isDefEq c.program program <&&> isDefEq c.fn fn) do continue
    if options.any (fun (o : Candidate) => o.type == c.type) then continue
    options := options.push c
  if options.isEmpty then
    throwError "no paired resource proof for call to {fn} in {program}"
  if options.size > 1 then
    options ← options.filterM fun c => accepts c args entry
    if options.isEmpty then
      throwError "no competing domain could be proved for {fn}, select one with ram_source_bounds using"
    if options.size > 1 then
      throwError "multiple applicable resource proofs for {fn}, select one with ram_source_bounds using"
  let some picked := options[0]? | failure
  Term.exprToSyntax picked.proof

private def step (helpers hints : Array (TSyntax `term)) : TacticM Unit :=
    withoutRecover <| focus do
  let candidates ← collect helpers
  evalTactic (← `(tactic| apply StmtWorkDepth.mono))
  WorkDepthTactic.inferBounds #[] (some (choose candidates))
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
