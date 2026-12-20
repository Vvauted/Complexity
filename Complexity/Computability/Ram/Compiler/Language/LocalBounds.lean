/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallInputs
import Complexity.Language.Tactic.CallSelection

/-!
# Choose a paired resource theorem at the reached call

`ram_source_bounds +local` considers determined local `FunctionWorkDepth`
proofs and optional explicit helpers. A listed family can have data
parameters determined by its input domain. The tactic checks the current program and
function. If several different domains match, it tests the preconditions
at the actual call before choosing. Use explicit `ram_source_bounds using`
when more than one contract applies or a mathematical input needs guidance.
-/

namespace Ram.LanguageCompiler.LocalBounds

open Lean Meta Elab Tactic

open Complexity.Language.CallSelection (Candidate)

/-- Only explicit evidence is renamed. Callers can include successful
evaluation equations among the hints for a paired chain. -/
private def collect (helpers : Array (TSyntax `term)) (both := false)
    (viaTable : Option (TSyntax `term) := none) : TacticM (Array Candidate) := do
  let known := fun (e : Lean.Expr) =>
    e.isAppOfArity ``FunctionWorkDepth 6 ||
      (both && e.isAppOfArity ``Complexity.Language.FunctionTotal 5)
  let expected := if both then
      "expected a determined FunctionWorkDepth, FunctionTotal or successful evaluation proof"
    else "expected a determined FunctionWorkDepth proof"
  let transport : Option (Candidate → TacticM Lean.Expr) := viaTable.map fun bridge (c : Candidate) => do
    let proof ← Term.exprToSyntax c.proof
    let linked ← if c.type.isAppOf ``FunctionWorkDepth then
        `(ram_source_imported% (FunctionWorkDepth.renameCalls $bridge $proof))
      else
        `(ram_source_imported% (Complexity.Language.FunctionTotal.renameCalls $bridge $proof))
    elabTerm linked none
  Complexity.Language.CallSelection.collect helpers known both expected transport

private def choose (candidates : Array Candidate) (program stmt entry : Lean.Expr)
    (total := false) (chain := false) : TacticM (TSyntax `term) := do
  let check : TacticM Unit := do
    Ram.LanguageCompiler.Tactic.normalizeValues
    Ram.LanguageCompiler.Tactic.onGoals (evalTactic (← `(tactic| ram_call_input)))
  let ordered := if chain then "ram_source_calls using" else "ram_source_bounds using"
  let kind := if total then ``Complexity.Language.FunctionTotal else ``FunctionWorkDepth
  let pool := candidates.filter (·.type.getForallBody.isAppOf kind)
  let role := if total then "source" else "resource"
  Complexity.Language.CallSelection.select pool program stmt entry check role ordered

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
