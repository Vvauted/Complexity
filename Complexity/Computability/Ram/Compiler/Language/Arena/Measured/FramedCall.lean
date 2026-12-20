/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.CallWitness
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedContract
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume
import Complexity.Language.Heap.Automation

/-!
# Carry heap observations between measured calls

`arena_call contract c` invokes a fixed contract, attempts `heap_frame` on
its inputs and resumes the measured continuation. Conjunctive
postconditions may be presented through reducible definitions. Supply `via embedding`
for imports. Use `arena_call using run, total` with a measured body and
its source specification. Add `given h` to specialize their proof arguments
with the same observed execution before proving word ranges. Both forms accept `as value heap post fits`.
Use `arena_call +guards` to retain simplified branch observations at the next effect.

Each unsolved input stays before the resumed goals. The call rules
supply the price and actual heap. No postcondition from this invocation
is available when the command attempts its own input conditions.
-/

namespace Ram.LanguageCompiler.FramedCall

open Lean Meta Elab Tactic

/-- Only use frame search on determined inputs. In particular it should
not choose a missing mathematical snapshot or instantiate a budget. -/
private def tryInput : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.hasExprMVar then return
  discard <| tryTactic (evalTactic (← `(tactic| heap_frame)))

/-- Find the continuation by its type. A depth or input goal can be
generated on either side of it by elaboration of the supplied terms.
The resume command also validates the result, heap and width. -/
private def isContinuation (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  unless type.isForall do return false
  forallTelescope type fun xs conclusion => do
    let result := conclusion.consumeMData.headBeta.consumeMData
    let_expr ArenaReturns _ _ width _ _ _ _ _ _ _ _ _ := result | return false
    let #[value, heap, _, fits] := xs | return false
    let range := (← inferType fits).consumeMData.headBeta.consumeMData
    let_expr ValueFits w _ v := range | return false
    withNewMCtxDepth do
      unless ← isDefEq (← inferType heap) (mkConst ``Complexity.Language.Heap) do return false
      isDefEq w width <&&> isDefEq v value

/-- Discharge any proved frame premises and resume exactly one continuation. -/
def resumeCall (step resume : TacticM Unit) : TacticM Unit := withoutRecover <| focus do
  step
  let goals ← getUnsolvedGoals
  let [tail] ← goals.filterM (fun g => do isContinuation g)
    | throwError "expected one measured continuation, use the separate invocation and resume commands"
  setGoals (goals.erase tail)
  Tactic.onGoals tryInput
  let unresolved ← getUnsolvedGoals
  setGoals [tail]
  resume
  setGoals (unresolved ++ (← getUnsolvedGoals))

private def invoke (guards : Bool) (step : TSyntax `tactic)
    (names : Option (Name × Name × Name × Name)) : TacticM Unit :=
  resumeCall (evalTactic step)
    (if guards then Resume.resumeWithGuards true names else Resume.resume true names)

/-- Invoke a local or imported fixed contract and resume with its frame. -/
syntax "arena_call" (" +guards")? &"contract" term:max (&"via" term:max)?
  (&"as" ident ident ident ident)? : tactic

/-- Invoke a measured body with its total specification and resume. -/
syntax "arena_call" (" +guards")? " using " term:max ", " term:max
  (&"given" term:max)? (&"as" ident ident ident ident)? : tactic

private def requested (v h p r : Option Ident) : Option (Name × Name × Name × Name) := do
  return ((← v).getId, (← h).getId, (← p).getId, (← r).getId)

elab_rules : tactic
  | `(tactic| arena_call $[+guards%$g]? contract $c $[via $emb]? $[as $v $h $p $r]?) => do
    invoke g.isSome (← `(tactic| arena_invoke_fixed contract $c $[via $emb]?))
      (requested v h p r)
  | `(tactic| arena_call $[+guards%$g]? using $run, $total $[given $w]? $[as $v $h $p $r]?) => do
    let step ← match w with
      | some proof => `(tactic| arena_invoke using $run, $total given $proof)
      | none => `(tactic| arena_invoke using $run, $total)
    invoke g.isSome step (requested v h p r)

end Ram.LanguageCompiler.FramedCall
