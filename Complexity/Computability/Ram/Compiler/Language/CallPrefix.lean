/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Complexity.Computability.Ram.Compiler.Language.WorkDepthSteps
import Complexity.Language.Tactic.Effects

/-!
# Local work before a paired call

Follow only a determined prefix. The proof passed to each rule includes
the actual access or test at its entry. A write can come from a
known equation or from current contents and a proved index bound. The rules infer the outer work
and depth expressions from a single continuation. The next call still
needs its own functional and resource contracts.
-/

namespace Ram.LanguageCompiler.CallPrefix

open Lean Meta Elab Tactic
open Complexity.Language

private def one (g : MVarId) (name : Name) : MetaM MVarId := do
  let [next] ← g.apply (mkConst name) { newGoals := .nonDependentOnly } | failure
  return next

/-- Keep the local guard path cheap. A comparison that needs arithmetic
or a chain of equalities can instead use the full guard solver. -/
private def branch (ctx : MkSimpContextResult) (atom entry : Lean.Expr) : TacticM Unit := do
  let g ← getMainGoal
  if let some (yes, proof) ← observing? (SourceGuard.select ctx g atom entry (contents := true)) then
    let name := if yes then ``StmtWorkDepth.ite_true else ``StmtWorkDepth.ite_false
    let [test, body] ← g.apply (mkConst name) { newGoals := .nonDependentOnly } | failure
    unless ← isDefEq (← test.getType) (← inferType proof) do failure
    test.assign proof
    replaceMainGoal [body]
    return
  for name in [``StmtWorkDepth.ite_true, ``StmtWorkDepth.ite_false] do
    if ← tryTactic (withoutRecover do
        let [test, body] ← g.apply (mkConst name) { newGoals := .nonDependentOnly } | failure
        replaceMainGoal [test, body]
        focusAndDone Ram.LanguageCompiler.Tactic.closeBranchGuard) then return
  throwError "cannot select the test before the next call{indentExpr atom}"

/-- Follow a prefix of local operations until the call for the next
contract pair. Never descend into an arbitrary sequence or a callee. -/
def reach : TacticM Lean.Expr := do
  let ctx ← withMainContext SourceGuard.rules
  repeat
    let stmt ← Ram.LanguageCompiler.Tactic.exposeStatement 4
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    let entry := target.getAppArgs[5]!
    if stmt.hasMVar || entry.hasMVar then
      throwError "the next call requires a determined statement and input state"
    if stmt.isAppOf ``Complexity.Language.Stmt.call then return stmt
    if stmt.isAppOf ``Complexity.Language.Stmt.seq then
      let first ← g.withContext (whnf stmt.getAppArgs[3]!)
      if first.isAppOf ``Complexity.Language.Stmt.call then return stmt
      if first.isAppOf ``Complexity.Language.Stmt.assign then
        replaceMainGoal [← one g ``StmtWorkDepth.seq_assign]
      else if first.isAppOf ``Complexity.Language.Stmt.write then
        replaceMainGoal [← SourcePath.advanceAccess ctx ``StmtWorkDepth.seq_write true]
      else
        throwError "unsupported sequence before the next call{indentExpr first}"
    else if stmt.isAppOf ``Complexity.Language.Stmt.letPrim then
      replaceMainGoal [← one g ``StmtWorkDepth.letPrim]
    else if stmt.isAppOf ``Complexity.Language.Stmt.read then
      replaceMainGoal [← SourcePath.advanceAccess ctx ``StmtWorkDepth.read false]
    else if stmt.isAppOf ``Complexity.Language.Stmt.ite then
      withMainContext <| branch ctx stmt.getAppArgs[3]! entry
    else
      throwError "expected a call after the known source steps, reached {stmt.getAppFn}"
  failure

end Ram.LanguageCompiler.CallPrefix
