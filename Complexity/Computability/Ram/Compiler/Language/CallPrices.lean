/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.PriceBound
import Lean.Elab.Tactic.Simp

/-!
# Normalize an inferred work and depth pair inside the call that binds it

A callee can use a returned value or a new heap in its input predicate.
The chosen uniform cost of the continuation must be independent of those
local witnesses. First infer its actual two allowances. Apply specified
mathematical identities to each operand before leaving this continuation.
The identities are unavailable to contract selection and input proofs.
-/

namespace Ram.LanguageCompiler.CallPrices

open Lean Meta Elab Tactic

/-- Elaborate the author's rules once, in the surrounding context. -/
def rules (hints : Array (TSyntax `term)) : TacticM MkSimpContextResult := withMainContext do
  let lemmas ← hints.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
  let stx ← `(tactic| simp (config := { failIfUnchanged := false }) only [$lemmas,*])
  mkSimpContext stx false

/-- Rewrite the inferred operand of one comparison, keeping the original
allowance and goal tag. The proof of the rewrite stays in this context. -/
private def normalize (ctx : MkSimpContextResult) (g : MVarId)
    (kind : String) : MetaM MVarId := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless target.isAppOfArity ``LE.le 4 && target.getAppArgs[0]!.isConstOf ``Nat do
    throwError "expected the {kind} comparison of a call chain"
  let price := target.appFn!.appArg!
  if price.hasExprMVar then throwError "incomplete inferred {kind}{indentExpr price}"
  let result ← withNewMCtxDepth do
    let (r, _) ← Meta.simp price ctx.ctx ctx.simprocs
    return r
  if result.expr.hasExprMVar then
    throwError "the rewrite left unknowns in the inferred {kind}{indentExpr result.expr}"
  if price == result.expr then return g
  let remaining := mkApp2 target.appFn!.appFn! result.expr target.appArg!
  let rest ← mkFreshExprSyntheticOpaqueMVar remaining (← g.getTag)
  let eq ← result.getProof
  let step ← mkAppM ``le_of_eq #[eq]
  g.assign (← mkAppM ``Nat.le_trans #[step, rest])
  return rest.mvarId!

private def prices (ctx : MkSimpContextResult) (upper : Array Lean.Expr) : TacticM (MVarId × MVarId) := do
  let [work, depth] ← getUnsolvedGoals
    | throwError "expected a fully priced continuation before comparing its work and depth"
  let work ← PriceBound.boundOperand upper (← normalize ctx work "work")
  let depth ← PriceBound.boundOperand upper (← normalize ctx depth "depth")
  return (work, depth)

private def exactPrice (g : MVarId) (kind : String) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let price := t.appFn!.appArg!
  let h ← mkAppM ``Nat.le_refl #[price]
  unless ← isDefEq (← inferType h) t do
    throwError "the continuation's {kind} cannot be fixed before the call{indentExpr price}\nSupply a price identity or prove a separate uniform bound."
  g.assign h

/-- Infer a fresh inner pair before the structural driver sees the next
statement. Use scoped unification to set the two earlier allowances. -/
def inside (ctx : MkSimpContextResult) (body : TacticM Unit)
    (upper : Array Lean.Expr := #[]) : TacticM Unit :=
    withoutRecover <| focusAndDone do
  evalTactic (← `(tactic| apply StmtWorkDepth.mono))
  focusAndDone body
  let (work, depth) ← prices ctx upper
  exactPrice work "work"
  exactPrice depth "depth"
  setGoals []

/-- Keep the final two comparisons available for an explicit upper bound. -/
def outside (ctx : MkSimpContextResult) (upper : Array Lean.Expr := #[]) : TacticM Unit := do
  let (work, depth) ← prices ctx upper
  setGoals [work, depth]

end Ram.LanguageCompiler.CallPrices
