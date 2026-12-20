/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Layout
import Lean.Elab.Tactic

/-!
# Word ranges of generated source arguments

`ram_arguments` decomposes an `EnvFits` goal into the ranges of the actual
arguments. `ram_arguments using launch.arguments` uses such a proof to
establish individual ranges or conjunctions, in any order. A buffer contributes
its length. Heap validity, separation and bounds on computed values require
their own evidence. A registered program can supply `p.args_fit admitted`
even when its parameter environment is hidden by a signature cast.
For an optional argument, a local equation identifying its `some` value
also exposes the tag and payload ranges without splitting on the option.
-/

namespace Ram.LanguageCompiler.ArgumentTactic

open Lean Meta Elab Tactic

/-- A launch indexes the environment by a lookup in the signature table.
Recover the definitionally equal parameter list from the actual tuple so the
structural lemmas match without unfolding the table or the program. -/
private def exposeArguments? (type : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let_expr EnvFits _ w args := type |
    throwError "expected EnvFits evidence, got{indentExpr type}"
  let args ← withReducible (whnf args)
  unless args.isAppOf ``Complexity.Language.Env.cons ||
      args.isConstOf ``Complexity.Language.Env.empty do
    return none
  return some (← mkAppM ``EnvFits #[w, args])

/-- If the argument values are behind a cast, use the signature to
project their ranges instead. This does not unfold the values or the heap. -/
private theorem firstRange {τ : Complexity.Language.Ty} {Γ} {w : Nat}
    {env : Complexity.Language.Env (τ :: Γ)} (h : EnvFits w env) :
    ValueFits w env.head := h .here

private partial def projectRanges (params proof : Lean.Expr) : MetaM Lean.Expr := do
  checkSystem "ram_arguments"
  let params ← whnf params
  if params.isAppOf ``List.nil then return mkConst ``True.intro
  let_expr List.cons _ _ rest := params |
    throwError "could not determine the parameter list for ram_arguments"
  let head ← mkAppM ``firstRange #[proof]
  let tail ← projectRanges rest (← mkAppM ``EnvFits.tail #[proof])
  mkAppM ``And.intro #[head, tail]

private def decompose (loc : Option (TSyntax ``Lean.Parser.Tactic.location)) : TacticM Unit := do
  evalTactic (← `(tactic|
    simp only [EnvFits.cons_nat_iff, EnvFits.cons_buffer_iff,
      EnvFits.cons_iff, EnvFits.empty, ValueFits, true_and, and_true] $[$loc]?))

private theorem someRange {τ : Complexity.Language.Ty} {w : Nat}
    {arg : Option (Complexity.Language.Value τ)} {value : Complexity.Language.Value τ}
    (fits : ValueFits w (τ := .option τ) arg) (tag : arg = some value) :
    ValueFits w (τ := .option τ) (some value) := tag ▸ fits

/-- Transport only this optional range along a matching local equation. -/
private def knownSome? (range : LocalDecl) : MetaM (Option Lean.Expr) := do
  let_expr ValueFits w ty arg := range.type | return none
  let_expr Complexity.Language.Ty.option τ := ty | return none
  let transport := mkApp3 (mkConst ``someRange) τ w arg
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let_expr Eq _ lhs rhs := decl.type | continue
    if rhs.isAppOf ``Option.some then
      if ← withNewMCtxDepth <| withReducible (isDefEq arg lhs) then
        return some (mkApp3 transport rhs.appArg! range.toExpr decl.toExpr)
    if lhs.isAppOf ``Option.some then
      if ← withNewMCtxDepth <| withReducible (isDefEq arg rhs) then
        return some (mkApp3 transport lhs.appArg! range.toExpr (← mkEqSymm decl.toExpr))
  return none

/-- Expose only the supplied conjunction. Individual assumptions match even
when a caller's goal still contains projections from a generated tuple. -/
private partial def splitRanges (h : TSyntax `ident) : TacticM Unit := withMainContext do
  let some decl := (← getLCtx).findFromUserName? h.getId | return
  unless decl.type.isAppOf ``And do
    let some proof ← knownSome? decl | return
    let name ← mkFreshUserName `payloadRange
    let goal ← (← getMainGoal).assert name (← inferType proof) proof
    let (_, goal) ← goal.intro name
    replaceMainGoal [goal]
    let payload := mkIdent name
    decompose (some (← `(Lean.Parser.Tactic.location| at $payload:ident)))
    splitRanges payload
    return
  let left := mkIdent (← mkFreshUserName `argumentRange)
  let right := mkIdent (← mkFreshUserName `argumentRange)
  evalTactic (← `(tactic| rcases $h:ident with ⟨$left:ident, $right:ident⟩))
  splitRanges left
  splitRanges right

/-- Introduce the scalar ranges justified by a supplied environment.
Keep the original goal open for a subsequent proof at those ranges. -/
def exposeRanges (evidence : TSyntax `term) : TacticM Unit := do
  let name ← mkFreshUserName `argumentRanges
  withMainContext do
    -- Keep the implicit type of the first variable lookup unapplied.
    let expected ← Term.elabTerm (← `(EnvFits _ _)) none
    let proof ← Term.elabTermEnsuringType evidence expected
    let expected ← instantiateMVars expected
    let (type, proof) ← match ← exposeArguments? expected with
      | some type => pure (type, proof)
      | none =>
        let_expr EnvFits params _ _ := expected |
          throwError "expected an EnvFits proof"
        let ranges ← projectRanges params proof
        pure (← inferType ranges, ranges)
    let goal ← (← getMainGoal).assert name type proof
    let (_, goal) ← goal.intro name
    replaceMainGoal [goal]
  let h := mkIdent name
  decompose (some (← `(Lean.Parser.Tactic.location| at $h:ident)))
  splitRanges h

/-- Prove `EnvFits w (Family.f_args ...)` or use an existing `EnvFits` proof
such as `launch.arguments`. Split conjunctions and try assumptions and linear
arithmetic, leaving each missing range as a separate proof obligation. -/
syntax (name := ramArguments) "ram_arguments" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| ram_arguments $[using $evidence]?) => focus do
    if let some evidence := evidence then
      exposeRanges evidence
    else
      liftMetaTactic1 fun goal => do
        let target ← instantiateMVars (← goal.getType)
        let some type ← exposeArguments? target |
          throwError "expected a generated argument tuple or explicit environment, got{indentExpr target}"
        goal.replaceTargetDefEq type
      decompose none
    unless (← getUnsolvedGoals).isEmpty do
      evalTactic (← `(tactic|
        (repeat' apply And.intro) <;> first
          | assumption
          | exact Nat.two_pow_pos _
          | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption))
          | omega
          | skip))

end Ram.LanguageCompiler.ArgumentTactic
