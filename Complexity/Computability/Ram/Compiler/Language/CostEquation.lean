/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CodeSize
import Lean.Elab.Tactic.Simp

/-!
# Expose the fixed part of a named bound

`ram_cost_eq layer := coefficient [helperMaximum]` introduces an equation
for a named natural number. The left side keeps its spelling, so the same
coefficient can still multiply a progress inequality. The right side uses
the compiler's static code size equations for visible source bodies.
The optional simplifications name other parts of the allowance to expose.

The equation alone gives no upper bound on execution. The structural
work proof must still account for the reached calls and iterations.
-/

namespace Ram.LanguageCompiler.CostEquation

open Lean Meta Elab Tactic

/-- Only inspect statement arguments of the exact size operation.
The locals table, helper programs and user measures stay symbolic. -/
private def exposeBodies (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (pre := fun t => do
    let_expr sourceCodeSize _ _ _ _ body := t | return .continue
    if body.hasLooseBVars then return .continue
    let head ← whnf body
    return .done (mkApp t.appFn! head))

private def expand (label : Ident) (price : TSyntax `term)
    (hints : Array (TSyntax `term)) : TacticM Unit :=
    withoutRecover <| withMainContext do
  let amount ← instantiateMVars (← elabTerm price (some (mkConst ``Nat)))
  if amount.hasMVar then throwErrorAt price "expected a determined natural price"
  let some body ← unfoldDefinition? amount
    | throwErrorAt price "expected a named cost definition"
  let rules ← hints.mapM fun hint => `(Lean.Parser.Tactic.simpLemma| $hint:term)
  let stx ← `(tactic| simp only [$rules,*])
  let initial ← mkSimpContext stx false
  let (named, _) ← Meta.simp body initial.ctx initial.simprocs
  let sizes ← exposeBodies named.expr
  let sizeRules ← `(tactic| simp +arith only [
    sourceCodeSize, primCodeSize, readCodeSize, writeCodeSize, readNodeCodeSize,
    consNodeCodeSize, sliceCodeSize])
  let ctx ← mkSimpContext sizeRules false
  let (result, _) ← Meta.simp sizes ctx.ctx ctx.simprocs
  let proof ← mkEqTrans (← named.getProof) (← result.getProof)
  let type ← mkEq amount result.expr
  if type.hasMVar || proof.hasMVar then throwErrorAt price "cost equation has unresolved terms"
  let (_, next) ← (← getMainGoal).note label.getId proof (some type)
  replaceMainGoal [next]

/-- Name a compiler size expansion without rewriting the coefficient in the goal. -/
syntax "ram_cost_eq " ident " := " term:max (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_cost_eq $label:ident := $price $[[$hints,*]]?) =>
    expand label price (hints.map (·.getElems) |>.getD #[])

end Ram.LanguageCompiler.CostEquation
