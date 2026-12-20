/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Lean.Meta.Tactic.Subst

/-!
# Resume a measured return using its own postcondition

After `arena_invoke` or `arena_invoke_fixed`, use `arena_resume` on
the continuation. Only unconditional equalities in the postcondition
can replace the actual result or heap. Other conjuncts are local facts.
The existing return pass handles ordinary bindings, branches and returns.
For opaque observations use `arena_resume as value heap post fits` to name
the retained facts. A result or heap eliminated by substitution is no
longer a local variable.
-/

namespace Ram.LanguageCompiler.Resume

open Lean Meta Elab Tactic

/-- Preserve the original observation. Project conjunctions only.
In particular, neither an implication nor a case distinction exports
its conclusion as an unconditional equality. -/
private partial def projections (expose : Bool) (proof : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  let head ← if expose then withReducible (whnf type) else pure type
  if head.isAppOf ``And then
    let left ← projections expose (← mkAppM ``And.left #[proof])
    return left ++ (← projections expose (← mkAppM ``And.right #[proof]))
  return #[proof]

private def unpack (expose : Bool) (goal : MVarId) (post : FVarId) :
    MetaM (MVarId × Array FVarId) := goal.withContext do
  let facts ← projections expose (mkFVar post)
  let mut current := goal
  let mut equations := #[]
  for fact in facts do
    let type := (← instantiateMVars (← inferType fact)).consumeMData.headBeta.consumeMData
    if type.isConstOf ``True then continue
    let mut id := post
    unless fact == mkFVar post do
      let name ← current.withContext <| mkFreshUserName `callFact
      let updated ← current.assert name type fact
      let (fresh, next) ← updated.intro name
      current := next
      id := fresh
    if type.isAppOf ``Eq then equations := equations.push id
  return (current, equations)

/-- Revert only via proofs from this observation. Track the identities
of declarations across dependent substitution. Neither orientation of
an equation may eliminate an unrelated caller variable. -/
private def replaceObserved (goal : MVarId) (outputs equations : Array FVarId) :
    MetaM MVarId := do
  let mut goal := goal
  let mut subst : FVarSubst := {}
  for original in outputs do
    let output := subst.get original
    unless output.isFVar do continue
    for eq in equations do
      let proof := subst.get eq
      unless proof.isFVar do continue
      let id := proof.fvarId!
      let ctx ← goal.withContext getLCtx
      let some decl := ctx.find? id | continue
      let type := decl.type.consumeMData.headBeta.consumeMData
      let some (_, lhs, rhs) := type.eq? | continue
      let reverse := rhs.consumeMData == output
      unless reverse || lhs.consumeMData == output do continue
      if let some (updated, next) ← substCore? goal id reverse subst then
        goal := next
        subst := updated
        break
  return goal

/-- Open the measured continuation, optionally looking through reducible
views of conjunctions. The original observation remains available. Leave
the first instruction for the chosen continuation driver. -/
def openPost (expose : Bool) (requested : Option (Name × Name × Name × Name)) :
    TacticM Unit := withoutRecover <| focus <| withMainContext do
  let names ← match requested with
    | some (v, h, p, r) => pure #[v, h, p, r]
    | none =>
      #[`callResult, `callHeap, `callPost, `callFits].mapM fun name => mkFreshUserName name
  let initial ← getMainGoal
  let (value, goal) ← initial.intro names[0]!
  let (heap, goal) ← goal.intro names[1]!
  let (post, goal) ← goal.intro names[2]!
  let (fits, goal) ← goal.intro names[3]!
  let valid ← goal.withContext <| withNewMCtxDepth do
    let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta.consumeMData
    let_expr ArenaReturns _ _ width _ _ _ _ _ _ _ _ _ := target | return false
    let range := (← instantiateMVars (← fits.getType)).consumeMData.headBeta.consumeMData
    let_expr ValueFits w _ v := range | return false
    unless ← isDefEq w width <&&> isDefEq v (mkFVar value) do return false
    unless ← isDefEq (← heap.getType) (mkConst ``Complexity.Language.Heap) do return false
    isProp (← post.getType)
  unless valid do
    throwError "arena_resume expects the result, heap, postcondition and range of a measured call"
  let (goal, equations) ← unpack expose goal post
  let goal ← replaceObserved goal #[value, heap] equations
  setGoals [goal]

private def resumeCore (guards expose : Bool) (requested : Option (Name × Name × Name × Name)) :
    TacticM Unit := do
  openPost expose requested
  if guards then Tactic.returnToEffectWithGuards else Tactic.returnToEffect

/-- Use the original continuation behavior without deriving guard facts. -/
def resume (expose : Bool) (requested : Option (Name × Name × Name × Name)) :
    TacticM Unit := resumeCore false expose requested

/-- Keep branch comparisons as observations visible at later effects. -/
def resumeWithGuards (expose : Bool) (requested : Option (Name × Name × Name × Name)) :
    TacticM Unit := resumeCore true expose requested

/-- Use a measured call's observations, keeping all input, price and
depth obligations of the original rule. -/
syntax "arena_resume" (" +guards")? (" as " ident ident ident ident)? : tactic

elab_rules : tactic
  | `(tactic| arena_resume $[+guards%$g]? $[as $v $h $p $r]?) => withMainContext do
    if let (some v, some h, some p, some r) := (v, h, p, r) then
      resumeCore g.isSome false (some (v.getId, h.getId, p.getId, r.getId))
    else
      resumeCore g.isSome false none

end Ram.LanguageCompiler.Resume
