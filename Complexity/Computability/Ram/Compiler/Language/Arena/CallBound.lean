/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.ExecutionCost
import Lean.Elab.Tactic

/-!
# Bound a measured call followed by several fixed-price paths

The callee charge may depend on the input. The remaining paths must
have closed instruction counts. Their maximum is built from the
expressions in the actual measured goals, without evaluating programs.
-/

namespace Ram.LanguageCompiler

/-- A call adds initialization and the charge of its continuation. -/
theorem callCost_add_le {signatures : List Complexity.Language.Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {steps price rest cap : Nat} (callee : steps ≤ price) (tail : rest ≤ cap) :
    callCost program fn (steps + 2) + rest ≤ callCost program fn (price + 2) + cap :=
  Nat.add_le_add (callCost_mono program fn (Nat.add_le_add_right callee 2)) tail

namespace Arena.Tactic

open Lean Meta Elab Tactic

private def suffixCharge (goal : MVarId) : MetaM Lean.Expr := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr LE.le _ _ lhs _ := target |
    throwError "expected a call charge inequality, got{indentExpr target}"
  let_expr HAdd.hAdd _ _ _ _ cost tail := lhs |
    throwError "expected a call followed by a suffix, got{indentExpr lhs}"
  unless cost.isAppOf ``Ram.LanguageCompiler.callCost do
    throwError "expected callCost at the start of the sum"
  if tail.hasFVar || tail.hasExprMVar then
    throwError "the suffix charge must be closed, got{indentExpr tail}"
  return tail

/-- Keep the maximum balanced. The proof for each path consists of its
own projections into this tree and uses no arithmetic search. -/
private partial def dominate (costs : Array Lean.Expr) :
    MetaM (Lean.Expr × Array Lean.Expr) := do
  if costs.isEmpty then throwError "expected at least one continuation cost"
  if costs.size == 1 then
    return (costs[0]!, #[← mkAppM ``Nat.le_refl #[costs[0]!]])
  let mid := costs.size / 2
  let (left, lp) ← dominate (costs.extract 0 mid)
  let (right, rp) ← dominate (costs.extract mid costs.size)
  let l ← mkAppM ``Nat.le_max_left #[left, right]
  let r ← mkAppM ``Nat.le_max_right #[left, right]
  let lp ← lp.mapM fun p => mkAppM ``Nat.le_trans #[p, l]
  let rp ← rp.mapM fun p => mkAppM ``Nat.le_trans #[p, r]
  return ((← inferType l).appArg!, lp ++ rp)

/-- Close a group of remaining call-price goals sharing the same
callee estimate and an open caller bound. Supply an upper bound on
the measured callee's core instructions, excluding initialization. -/
elab "arena_call_bound" " using " charge:term : tactic => withMainContext do
  let all ← getUnsolvedGoals
  -- Applying a structural rule can expose the same unknown price as
  -- a separate Nat goal. It must be determined by the checked bounds.
  let goals ← all.filterM fun g => g.withContext do isProp (← g.getType)
  if goals.isEmpty then throwError "expected at least one call charge inequality"
  let costs ← goals.toArray.mapM fun g => do suffixCharge g
  let (_, proofs) ← dominate costs
  for goal in goals, proof in proofs do
    setGoals [goal]
    withMainContext do
      let le ← Term.exprToSyntax proof
      evalTactic (← `(tactic| exact Ram.LanguageCompiler.callCost_add_le $charge $le))
  for goal in all do
    unless ← goal.isAssigned do
      throwError "a call price remains undetermined"

end Arena.Tactic
end Ram.LanguageCompiler
