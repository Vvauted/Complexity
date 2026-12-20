/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallBudget
import Complexity.Computability.Ram.Compiler.Language.CallPrices
import Complexity.Computability.Ram.Compiler.Language.LocalBounds

/-!
# Reuse source and resource contracts across a call chain

Use `ram_source_calls +local using [contracts]` with determined
`FunctionWorkDepth` and `FunctionTotal` proofs. An explicit theorem can
have data parameters determined by the domain at each call. An explicit
successful evaluation can supply the source contract for one invocation.
Give the collection in any order. Fully specified local hypotheses
are also available. An optional `via` transports
the explicitly supplied contracts into the current function table.

Select at the actual call. Candidates have to match the program and
function and establish their domain at this entry, including the heap
returned by a preceding call. If several apply, use the ordered form.
The numerical work and depth obligations are never used to choose.
-/

namespace Ram.LanguageCompiler.LocalCalls

open Lean Meta Elab Tactic

private abbrev Selector := Lean.Expr → Lean.Expr → Lean.Expr →
  TacticM (TSyntax `term × TSyntax `term)

/-- Stop before a suffix with no further contracts. Its work and depth
still have to be proved by the ordinary statement rules. In particular
a failed prefix cannot drop a later call from a successful proof. -/
private partial def follow (select : Selector) (started : Bool)
    (prices : Option MkSimpContextResult := none) (upper : Array Lean.Expr := #[]) : TacticM Unit := do
  let some stmt ← Tactic.tryCatchRestore (some <$> CallPrefix.reach) (fun ex => do
      if !started then throw ex
      return none) | return
  let (price, spec) ← withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let_expr StmtWorkDepth _ _ _ program _ entry _ _ := target
      | throwError "expected a paired statement bound"
    let call ← if stmt.isAppOf ``Complexity.Language.Stmt.seq then
        whnf stmt.getAppArgs[3]!
      else pure stmt
    select program call entry
  CallInputs.applyPair stmt price spec
  Ram.LanguageCompiler.Tactic.onGoals do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
    if t.isAppOf ``StmtWorkDepth then
      match prices with
      | none => follow select true
      | some ctx => CallPrices.inside ctx (upper := upper) do
        follow select true prices upper
        CallInputs.finishChain
    else if ← withMainContext (isProp t) then
      if t.hasExprMVar then
        throwError "the selected call input still has unknown parameters{indentExpr t}"
      CallInputs.closeWith "selected call input" (pure ()) none
    -- The unassigned work and depth are data. Only the proof of the
    -- continuation can determine them, never the local input solver.

private def run (supplied : Array (TSyntax `term)) (bridge : Option (TSyntax `term))
    (hints inequalities : Array (TSyntax `term)) : TacticM Unit := withoutRecover <| focus do
  let choose ← LocalBounds.pairSelector supplied bridge
  WorkDepthTactic.prepare
  Complexity.Language.SourceInput.unpack
  if hints.isEmpty && inequalities.isEmpty then
    focus (follow choose false)
    CallInputs.finishChain
  else
    let ctx ← CallPrices.rules hints
    let upper ← PriceBound.rules inequalities
    focusAndDone do
      follow choose false (some ctx) upper
      CallInputs.finishChain
    CallPrices.outside ctx upper

/-- Use already proved contracts at their actual entries, checking
the input at every use. Resolve ambiguities with the ordered form.
Optional `simp` rules normalize only inferred work and depth, including
inside a call whose returned value must not escape into the budget.
Use `upper [theorem]` for a proved upper bound on a varying measure. -/
syntax "ram_source_calls" " +local" (" using " "[" term,+ "]")? (" via " term:max)?
  (" simp " "[" term,+ "]")? (&"upper" "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_source_calls +local $[using [$hs,*]]? $[via $e]? $[simp [$rules,*]]?
      $[upper [$ineq,*]]?) =>
    run (hs.map (·.getElems) |>.getD #[]) e (rules.map (·.getElems) |>.getD #[])
      (ineq.map (·.getElems) |>.getD #[])

/-- Infer one checked pair of bounds on the given domain. The two
numbers must be determined independently of local return witnesses. -/
syntax "function_budget% " term:max term:max &"on" term:max " +local"
  (" using " "[" term,+ "]")? (" via " term:max)? (" simp " "[" term,+ "]")? (&"upper" "[" term,+ "]")? : term

macro_rules
  | `(function_budget% $p $fn on $pre +local $[using [$hs,*]]? $[via $e]?
      $[simp [$rules,*]]?
      $[upper [$ineq,*]]?) =>
    `(show FunctionBudgetOn $p $fn $pre from
       ⟨_, _, by
         ram_source_calls_intro
         ram_source_calls +local $[using [$hs,*]]? $[via $e]? $[simp [$rules,*]]?
           $[upper [$ineq,*]]?
         case budget => exact Nat.le_refl _
         case capacity => exact Nat.le_refl _⟩)

end Ram.LanguageCompiler.LocalCalls
