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
their own evidence.
-/

namespace Ram.LanguageCompiler.ArgumentTactic

open Lean Meta Elab Tactic

/-- A launch indexes the environment by a lookup in the signature table.
Recover the definitionally equal parameter list from the actual tuple so the
structural lemmas match without unfolding the table or the program. -/
private def exposeArguments (type : Lean.Expr) : MetaM Lean.Expr := do
  let_expr EnvFits _ w args := type |
    throwError "expected EnvFits evidence, got{indentExpr type}"
  let args ← withReducible (whnf args)
  unless args.isAppOf ``Complexity.Language.Env.cons ||
      args.isConstOf ``Complexity.Language.Env.empty do
    throwError "expected a generated argument tuple or explicit environment, got{indentExpr args}"
  mkAppM ``EnvFits #[w, args]

private def decompose (loc : Option (TSyntax ``Lean.Parser.Tactic.location)) : TacticM Unit := do
  evalTactic (← `(tactic|
    simp only [EnvFits.cons_nat_iff, EnvFits.cons_buffer_iff,
      EnvFits.cons_iff, EnvFits.empty, ValueFits, true_and, and_true] $[$loc]?))

/-- Expose only the supplied conjunction. Individual assumptions match even
when a caller's goal still contains projections from a generated tuple. -/
private partial def splitRanges (h : TSyntax `ident) : TacticM Unit := withMainContext do
  let some decl := (← getLCtx).findFromUserName? h.getId | return
  unless decl.type.isAppOf ``And do return
  let left := mkIdent (← mkFreshUserName `argumentRange)
  let right := mkIdent (← mkFreshUserName `argumentRange)
  evalTactic (← `(tactic| rcases $h:ident with ⟨$left:ident, $right:ident⟩))
  splitRanges left
  splitRanges right

/-- Prove `EnvFits w (Family.f_args ...)` or use an existing `EnvFits` proof
such as `launch.arguments`. Split conjunctions and try assumptions and linear
arithmetic, leaving each missing range as a separate proof obligation. -/
syntax (name := ramArguments) "ram_arguments" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| ram_arguments $[using $evidence]?) => focus do
    if let some evidence := evidence then
      let name ← mkFreshUserName `argumentRanges
      withMainContext do
        -- Keep the implicit type of the first variable lookup unapplied.
        let expected ← Term.elabTerm (← `(EnvFits _ _)) none
        let proof ← Term.elabTermEnsuringType evidence expected
        let type ← exposeArguments (← instantiateMVars expected)
        let goal ← (← getMainGoal).assert name type proof
        let (_, goal) ← goal.intro name
        replaceMainGoal [goal]
      let h := mkIdent name
      decompose (some (← `(Lean.Parser.Tactic.location| at $h:ident)))
      splitRanges h
    else
      liftMetaTactic1 fun goal => do
        let type ← exposeArguments (← instantiateMVars (← goal.getType))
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
