/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ObservedBranch
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic

/-!
# Measure the path justified by source observations

`arena_measure` follows returning statements, observed reads and stores.
It charges a single branch only after proving the actual test. An unknown
test needs both branches and their maximum. Use `+frame` to transport
reads across certified writes. Supply selected facts with `using [facts]`.
Missing observations, safety premises and arithmetic stay visible.
-/

namespace Ram.LanguageCompiler.MeasureTactic

open Lean Meta Elab Tactic

/-- A fixed allowance is checked after inferring the path charge. It
cannot influence a guard decision or choose a callee price. -/
private def prepare : TacticM (Option MVarId) := withMainContext do
  let g ← getMainGoal
  let type ← instantiateMVars (← g.getType)
  let some result ← whnfUntil type ``ArenaReturns
    | throwError "expected an ArenaReturns goal"
  let_expr ArenaReturns _ _ _ _ _ _ _ _ _ _ _ bound := result
    | throwError "expected a returning statement"
  if bound.isMVar then
    replaceMainGoal [← g.replaceTargetDefEq result]
    return none
  let work ← mkFreshExprMVar (mkConst ``Nat)
  let bodyType := mkAppN result.getAppFn (result.getAppArgs.set! 11 work)
  let body ← mkFreshExprSyntheticOpaqueMVar bodyType (← g.getTag)
  let check ← mkFreshExprSyntheticOpaqueMVar (← mkLE work bound) `budget
  g.assign (← mkAppM ``ArenaReturns.mono #[body, check])
  replaceMainGoal [body.mvarId!]
  return some check.mvarId!

/-- Stop at an unknown effect. A client that has call contracts can
continue from exactly that state and repeat the same operation. -/
def advance (frame : Bool) : TacticM Unit :=
  Tactic.observedReturn ``ArenaReturns.branch_true ``ArenaReturns.branch_false frame

/-- Try a single definitional step through a named price. Keep arithmetic
and recursive definitions opaque when comparing unrelated bounds. -/
private def samePrice : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let_expr LE.le _ _ cost allowed := ← instantiateMVars (← g.getType) | failure
  let unfolded ← unfoldDefinition? allowed
  unless ← withReducible (isDefEq cost (unfolded.getD allowed)) do failure
  g.assign (← mkAppM ``Nat.le_refl #[cost])
  replaceMainGoal []

/-- Use an inferred price or leave one comparison with the stated budget.
The continuation runs before attempting the comparison. -/
def measure (facts : Array (TSyntax `term)) (action : TacticM Unit) :
    TacticM Unit := withoutRecover <| focus do
  for fact in facts do Complexity.Language.Observations.exposeFacts fact
  let check ← prepare
  action
  if let some g := check then
    let rest ← getUnsolvedGoals
    setGoals [g]
    let type ← instantiateMVars (← g.getType)
    unless type.hasExprMVar do
      unless ← tryTactic samePrice do
        discard <| tryTactic <| focusAndDone <| evalTactic (← `(tactic| ram_bound))
    setGoals (rest ++ (← getUnsolvedGoals))

/-- Infer a path through a measured body, optionally carrying heap facts. -/
syntax "arena_measure" (" +frame")? (" using " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| arena_measure $[+frame%$frame]? $[using [$facts,*]]?) =>
    measure (facts.map (·.getElems) |>.getD #[]) (advance frame.isSome)

end Ram.LanguageCompiler.MeasureTactic
