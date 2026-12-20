/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Computability.Ram.Compiler.Language.CallInputs

/-!
# Specialize a measured call before solving its range conditions

Use `arena_invoke using price, total given h` when the measured theorem
takes a mathematical execution witness and additional proof arguments.
The same witness specializes the source theorem if it has proof
arguments. An already specialized source theorem is also accepted.
Call inputs and capacity are still obligations of the ordinary invocation.
-/

namespace Ram.LanguageCompiler.CallWitness

open Lean Meta Elab Tactic

/-- Inspect only explicit premises. Matching one premise must not fix an
unknown parameter while inspecting another. Ordinary elaboration of the
resulting application checks both the witness and the actual call. -/
private def positions (rule : TSyntax `term) (witness : Lean.Expr) :
    TacticM (Array Bool) := withoutModifyingState do
  let thm ← elabTermForApply rule
  let (args, kinds, _) ← forallMetaTelescope (← inferType thm)
  let mut slots := #[]
  for arg in args, kind in kinds do
    unless kind.isExplicit do continue
    let type ← instantiateMVars (← inferType arg)
    unless ← isProp type do
      throwErrorAt rule "supply data arguments before selecting a call witness"
    let matched ← withoutModifyingState <| withReducible <| isDefEq type witness
    slots := slots.push matched
  return slots

private def specializeRule (rule proof : TSyntax `term) (type : Lean.Expr)
    (required : Bool) : TacticM Unit := withMainContext do
  let slots ← positions rule type
  if slots.isEmpty && !required then
    evalTactic (← `(tactic| exact $rule))
    return
  unless (slots.filter id).size == 1 do
    throwErrorAt rule "expected exactly one explicit premise for the selected witness{indentExpr type}"
  let args ← slots.mapM fun selected => do
    if selected then pure proof else `(term| ?_)
  -- Elaborate the witness in the application before discharging other
  -- propositions. The strict input solver rejects undetermined goals.
  let mut app := rule
  for arg in args do app ← `(term| (($app) $arg))
  evalTactic (← `(tactic| refine $app))
  Ram.LanguageCompiler.Tactic.onGoals (evalTactic (← `(tactic| ram_call_input)))

/-- Use the selected witness at its unique position. Specialize a
polymorphic source theorem in the same way, or supply it directly. -/
syntax "arena_invoke" " using " term:max ", " term:max &"given" term:max : tactic

elab_rules : tactic
  | `(tactic| arena_invoke using $price, $total given $hint) =>
    withoutRecover <| focus <| withMainContext do
      let fact ← instantiateMVars (← elabTerm hint none)
      let type ← instantiateMVars (← inferType fact)
      unless !fact.hasExprMVar && !type.hasExprMVar && (← isProp type) do
        throwErrorAt hint "expected a determined proof for the call witness"
      let proof ← Term.exprToSyntax fact
      Ram.LanguageCompiler.Tactic.invokeMeasured
        (specializeRule price proof type true)
        (specializeRule total proof type false)

end Ram.LanguageCompiler.CallWitness
