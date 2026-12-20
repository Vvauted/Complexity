/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls
import Complexity.Language.Tactic.SourceTrace

/-!
# Measure one invocation from its successful source execution

`arena_measure from success using [measurements]` extracts the source
observations, follows the same control path, and uses its exact call
results for the return and heap of each child. The caller must prove
all resource and safety obligations. The successful evaluation alone
does not pay for a call.
-/

namespace Ram.LanguageCompiler.TraceTactic

open Lean Meta Elab Tactic

/-- The source execution and resource proof must start at the same
statement and state in the same program. A result-only claim cannot
specialize an unrelated measured goal. -/
private def checkEntry (proof : Lean.Expr) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some measured ← whnfUntil target ``ArenaReturns
    | throwError "expected a measured returning body"
  let_expr ArenaReturns _ program _ _ _ _ _ stmt entry _ _ _ := measured | failure
  let src ← Complexity.Language.SourceTrace.body proof
  let some wp ← whnfUntil (← inferType src) ``Complexity.Language.TotalWP
    | throwError "expected evidence of a source invocation"
  let_expr Complexity.Language.TotalWP _ _ _ pg body _ _ state := wp | failure
  unless ← withNewMCtxDepth (isDefEq program pg <&&> isDefEq entry state <&&>
      isDefEq stmt body) do
    throwError "the source evidence belongs to a different function body, input or heap"

/-- Reuse an observed execution, keeping its calls in program order. -/
syntax "arena_measure" &"from" term:max (" +frame")? (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| arena_measure from $success $[+frame%$frame]? $[using [$prices,*]]?) =>
    withoutRecover <| focus <| withMainContext do
      let proof ← instantiateMVars (← elabTerm success none)
      checkEntry proof
      let offers := prices.map (·.getElems) |>.getD #[]
      Complexity.Language.SourceTrace.extract proof #[] fun calls =>
        MeasureCalls.fromTrace calls offers frame.isSome

end Ram.LanguageCompiler.TraceTactic
