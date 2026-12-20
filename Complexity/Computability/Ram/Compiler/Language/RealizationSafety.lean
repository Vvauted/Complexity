/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallInputs
import Complexity.Computability.Ram.Compiler.Language.BufferAccess

/-!
# Close local safety obligations after structural realization

`ram_source_safe` checks a single determined goal. In addition to the facts
used by `ram_call_input`, it tries checked access witnesses and word ranges.
Use `ram_source_safe using [h, ...]` for selected observations, including a
successful read supplied after the structural rule has introduced its value.
Neither this step nor a fitting value implies that its successor fits.
-/

namespace Ram.LanguageCompiler.RealizationSafety

open Lean Meta Elab Tactic

/-- Try explicit successful reads as well as the implicit access rules.
A call may have introduced a new heap. The access theorem then requires
a proof that the two heaps coincide. -/
private def access : TacticM Unit := withMainContext do
  if ← tryTactic (focusAndDone (evalTactic (← `(tactic| buffer_access)))) then return
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    let some (_, lhs, rhs) := type.eq? | continue
    unless lhs.consumeMData.isAppOfArity ``Complexity.Language.Heap.read 4 &&
        rhs.isAppOf ``Except.ok && !type.hasExprMVar do continue
    let loaded ← Term.exprToSyntax decl.toExpr
    if ← tryTactic (focusAndDone (evalTactic (← `(tactic| buffer_access using $loaded)))) then
      return
  failure

/-- Handle Boolean encodings and align successful reads before retrying
arithmetic. The guard solver checks heap, view and index definitionally. -/
private def extra : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``Exists then return ← access
  unless target.isAppOf ``LT.lt || target.isAppOf ``LE.le do failure
  if ← tryTactic (focusAndDone (evalTactic (← `(tactic|
      first
      | exact Nat.two_pow_pos _
      | (apply Nat.one_lt_two_pow; omega)
      | (split <;> first | omega | exact Nat.two_pow_pos _ | (apply Nat.one_lt_two_pow; omega))))))
    then return
  Ram.LanguageCompiler.Tactic.closeBranchGuard

/-- Prove a whole arithmetic or access obligation locally. Selected facts
are available only in this attempt. If any part remains, the tactic fails. -/
syntax "ram_source_safe" (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_source_safe) =>
    CallInputs.closeWith "realization obligation" (pure ()) (some extra)
  | `(tactic| ram_source_safe using [$hints,*]) => do
    let prepare : TacticM Unit := do
      for hint in hints.getElems do Complexity.Language.Observations.exposeFacts hint
    CallInputs.closeWith "realization obligation" prepare (some extra)

end Ram.LanguageCompiler.RealizationSafety
