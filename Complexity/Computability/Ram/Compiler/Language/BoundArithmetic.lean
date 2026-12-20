/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic

/-!
# Arithmetic after structural resource analysis

Keep each symbolic call price available to caller hypotheses. When necessary,
also expose its decomposition into the body and the fixed charge for the
same program and function. Algorithm-specific simplifications are explicit.
-/

namespace Ram.LanguageCompiler.BoundArithmetic

open Lean Meta Elab Tactic

/-- Restrict evaluation to widths of known source types. Never normalize
a lowered body or attempt to evaluate a symbolic input. -/
private def widths : TacticM Unit := liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let target ← Meta.transform target (pre := fun e => do
    if e.isAppOf ``fieldCount && !e.hasLooseBVars then
      if let some n ← getNatValue? (← whnf e) then
        return .done (mkNatLit n)
    return .continue)
  return [← goal.replaceTargetDefEq target]

/-- Instantiate the call equation once per distinct application on the
comparison. The fresh equalities are facts for arithmetic. Rewriting the
right-hand side recursively would reintroduce a call at body cost zero. -/
private def callEquations : TacticM Unit := liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut goal := g
  let mut seen : ExprSet := {}
  repeat
    let some call := target.find? (fun e =>
      e.isAppOfArity ``callCost 4 && !e.hasLooseBVars && !seen.contains e) | break
    seen := seen.insert call
    let args := call.getAppArgs
    if (← getNatValue? args[3]!) == some 0 then continue
    let proof ← mkAppM ``callCost_eq_add #[args[1]!, args[2]!, args[3]!]
    let (_, next) ← (← goal.assert (← mkFreshUserName `charge) (← inferType proof) proof).intro1P
    goal := next
  return [goal]

/-- An unsuccessful optional pass must leave the exact mathematical goal
visible, including unresolved bounds in the original comparison. -/
private def close (hints : Array (TSyntax `term)) : TacticM Unit := withoutRecover <| focus do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  unless target.isAppOf ``LE.le && target.getAppArgs[0]!.isConstOf ``Nat &&
      !target.hasExprMVar do
    throwError "expected a determined Nat inequality"
  let mut rules : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for hint in hints do
    rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $hint:term))
  widths
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [primCodeSize, readCodeSize, readNodeCodeSize, consNodeCodeSize, writeCodeSize,
       sliceCodeSize, fieldCount, Complexity.Language.Env.head_cons,
       Complexity.Language.Env.tail_cons, Complexity.Language.Env.cons_here,
       Complexity.Language.Env.cons_there, Option.some.injEq, if_pos, if_neg,
       ite_true, ite_false, $rules,*]))
  unless (← getUnsolvedGoals).isEmpty do
    callEquations
    evalTactic (← `(tactic| omega))
  unless (← getUnsolvedGoals).isEmpty do failure

private def step (certs hints : Array (TSyntax `term)) : TacticM Unit := withoutRecover <| focus do
  if certs.isEmpty then evalTactic (← `(tactic| ram_source_bounds_step))
  else evalTactic (← `(tactic| ram_source_bounds_step using [$certs,*]))
  Ram.LanguageCompiler.Tactic.onGoals do
    discard <| tryTactic (close hints)

/-- Close one concrete or symbolic natural-number resource comparison.
Supply optional simplifications for mathematical definitions or branch facts. -/
syntax "ram_bound" (" [" term,+ "]")? : tactic

/-- Take a paired structural step and discharge the resulting arithmetic
where possible. Other obligations remain in the order of the structural step. -/
syntax "ram_source_bounds" (" using " "[" term,+ "]")? (" simp " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_bound) => close #[]
  | `(tactic| ram_bound [$hints,*]) => close hints.getElems
  | `(tactic| ram_source_bounds) => step #[] #[]
  | `(tactic| ram_source_bounds using [$certs,*]) => step certs.getElems #[]
  | `(tactic| ram_source_bounds simp [$hints,*]) => step #[] hints.getElems
  | `(tactic| ram_source_bounds using [$certs,*] simp [$hints,*]) =>
    step certs.getElems hints.getElems

end Ram.LanguageCompiler.BoundArithmetic
