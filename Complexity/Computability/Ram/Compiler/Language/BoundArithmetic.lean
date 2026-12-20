/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.BudgetConversion
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic

/-!
# Arithmetic after structural resource analysis

Keep each symbolic call price available to caller hypotheses. When necessary,
also expose its decomposition into the body and the fixed charge for the
same program and function. Algorithm-specific simplifications are explicit.
-/

namespace Ram.LanguageCompiler.BoundArithmetic

open Lean Meta Elab Tactic

/-- Restrict evaluation to widths of known source types. Never normalize
a lowered body or attempt to evaluate a symbolic input. -/
private def widths : TacticM Unit := liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let target ← Meta.transform target (pre := fun e => do
    if e.isAppOf ``fieldCount && !e.hasLooseBVars then
      if let some n ← getNatValue? (← whnf e) then
        return .done (mkNatLit n)
    return .continue)
  return [← goal.replaceTargetDefEq target]

/-- Instantiate the call equation once per distinct application on the
comparison. The fresh equalities are facts for arithmetic. Rewriting the
right-hand side recursively would reintroduce a call at body cost zero. -/
private def callEquations : TacticM Unit := liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut goal := g
  let mut seen : ExprSet := {}
  repeat
    let some call := target.find? (fun e =>
      e.isAppOfArity ``callCost 4 && !e.hasLooseBVars && !seen.contains e) | break
    seen := seen.insert call
    let args := call.getAppArgs
    if (← getNatValue? args[3]!) == some 0 then continue
    let proof ← mkAppM ``callCost_eq_add #[args[1]!, args[2]!, args[3]!]
    let (_, next) ← (← goal.assert (← mkFreshUserName `charge) (← inferType proof) proof).intro1P
    goal := next
  return [goal]

/-- Read an ordinary binary Nat application without reducing its arguments.
In particular a price may contain a large unevaluated program. -/
private def binary? (op method : Name) (arity : Nat) (e : Lean.Expr) :
    Option (Lean.Expr × Lean.Expr) := do
  let e := e.consumeMData
  let args := e.getAppArgs
  unless e.isAppOfArity op 2 ||
      (e.isAppOfArity method arity && args[0]!.isConstOf ``Nat &&
        (arity == 4 || (args[1]!.isConstOf ``Nat && args[2]!.isConstOf ``Nat))) do
    none
  return (args[args.size - 2]!.consumeMData, args.back!.consumeMData)

private def add? := binary? ``Nat.add ``HAdd.hAdd 6
private def mul? := binary? ``Nat.mul ``HMul.hMul 6

/-- Inspect addition only. An opaque measure is an atom, not an invitation
to unfold a user's well-founded recursion. -/
private partial def atoms (e : Lean.Expr) : List Lean.Expr :=
  if let some (a, b) := add? e then atoms a ++ atoms b
  else if e.isAppOfArity ``Nat.succ 1 then atoms e.appArg!
  else if e.isAppOf ``OfNat.ofNat || e.isRawNatLit then []
  else [e]

/-- Add equations instead of rewriting the original products. This leaves
both a caller's symbolic budget and its additive components available. -/
private partial def distribute (c : Lean.Expr) (left : Bool) (e : Lean.Expr) :
    MetaM (Array Lean.Expr) := do
  let some (x, y) := add? e | do
    if e.isAppOfArity ``Nat.succ 1 then
      let eq ← if left then mkAppM ``Nat.mul_succ #[c, e.appArg!]
        else mkAppM ``Nat.succ_mul #[e.appArg!, c]
      return (← distribute c left e.appArg!).push eq
    return #[]
  let eq ← if left then mkAppM ``Nat.mul_add #[c, x, y]
    else mkAppM ``Nat.add_mul #[x, y, c]
  return ((← distribute c left x) ++ (← distribute c left y)).push eq

/-- Scale only inequalities between the indices of products present in this
goal. Never multiply hypotheses together or treat progress as automatic.
The surrounding strict solver restores the goal on failure. -/
private def scaleProgress : TacticM Unit := liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut seen : ExprSet := {}
  let mut factors : Array (Lean.Expr × Lean.Expr × Bool) := #[]
  repeat
    let some e := target.find? (fun e =>
      (e.isAppOf ``HMul.hMul || e.isAppOf ``Nat.mul) && !seen.contains e &&
      (mul? e).isSome && !e.hasLooseBVars) | break
    seen := seen.insert e
    let some (x, y) := mul? e | continue
    if !(atoms x).isEmpty then factors := factors.push (x, y, true)
    if !(atoms y).isEmpty then factors := factors.push (y, x, false)
  if factors.isEmpty then failure
  -- Locally proved inequalities may retain already assigned placeholders.
  -- Resolve them before rejecting a genuinely undetermined index.
  let mut comparisons : Array (Lean.Expr × Lean.Expr × Lean.Expr × Bool) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.hasExprMVar then continue
    let strict := binary? ``Nat.lt ``LT.lt 4 type
    let some (x, y) := strict <|> binary? ``Nat.le ``LE.le 4 type | continue
    comparisons := comparisons.push (x, y, decl.toExpr, strict.isSome)
  let mut facts := #[]
  -- Keep the first orientation of each factor. Relate a reversed use by
  -- commutativity without introducing a global simp rule on products.
  let mut handled : ExprSet := {}
  for (c, _, left) in factors do
    if handled.contains c then continue
    handled := handled.insert c
    let mut indices : ExprSet := {}
    for (k, value, orientation) in factors do
      if c != k then continue
      if left != orientation then
        facts := facts.push (← mkAppM ``Nat.mul_comm #[c, value])
      for x in atoms value do indices := indices.insert x
      facts := facts ++ (← distribute c left value)
    for (x, y, h, strict) in comparisons do
      let a := atoms x
      let b := atoms y
      if a.isEmpty || b.isEmpty || !(a ++ b).all indices.contains then continue
      let le ← if strict then mkAppM ``Nat.succ_le_of_lt #[h] else pure h
      let scaled ← mkAppM (if left then ``Nat.mul_le_mul_left else ``Nat.mul_le_mul_right) #[c, le]
      facts := facts.push scaled
      let lower := if strict then mkApp (mkConst ``Nat.succ) x else x
      facts := facts ++ (← distribute c left lower) ++ (← distribute c left y)
  let mut goal := g
  for h in facts do
    if seen.contains h then continue
    seen := seen.insert h
    let (_, next) ← goal.note (← mkFreshUserName `scale) h
    goal := next
  if goal == g then failure
  return [goal]

/-- Keep the supplied inequalities in their own notation when possible. -/
private def solveComparison : TacticM Unit := do
  callEquations
  unless ← tryTactic (evalTactic (← `(tactic| omega))) do
    scaleProgress
    evalTactic (← `(tactic| omega))

/-- An unsuccessful optional pass must leave the exact mathematical goal
visible, including unresolved bounds in the original comparison. -/
def close (hints : Array (TSyntax `term)) : TacticM Unit := withoutRecover <| focus do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  unless target.isAppOf ``LE.le && target.getAppArgs[0]!.isConstOf ``Nat &&
      !target.hasExprMVar do
    throwError "expected a determined Nat inequality"
  let mut rules : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for hint in hints do
    rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $hint:term))
  widths
  let simplify ← `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [primCodeSize, readCodeSize, readNodeCodeSize, consNodeCodeSize, writeCodeSize,
       sliceCodeSize, fieldCount, Complexity.Language.Env.head_cons,
       Complexity.Language.Env.tail_cons, Complexity.Language.Env.cons_here,
       Complexity.Language.Env.cons_there, Option.some.injEq, if_pos, if_neg,
       ite_true, ite_false, $rules,*])
  evalTactic simplify
  unless (← getUnsolvedGoals).isEmpty do
    unless ← tryTactic solveComparison do
      liftMetaTactic fun g => g.withContext do
        let type ← instantiateMVars (← g.getType)
        let changed ← convertBudgets type
        if changed == type then failure
        return [← g.replaceTargetDefEq changed]
      -- A newly visible field can itself use one of the caller's
      -- named coefficients. Keep both sides in the same notation.
      evalTactic simplify
      unless (← getUnsolvedGoals).isEmpty do solveComparison
  unless (← getUnsolvedGoals).isEmpty do failure

private def step (certs hints : Array (TSyntax `term)) : TacticM Unit := withoutRecover <| focus do
  if certs.isEmpty then evalTactic (← `(tactic| ram_source_bounds_step))
  else evalTactic (← `(tactic| ram_source_bounds_step using [$certs,*]))
  Ram.LanguageCompiler.Tactic.onGoals do
    discard <| tryTactic (close hints)

/-- Close one concrete or symbolic natural-number resource comparison.
Supply optional simplifications for mathematical definitions or branch facts. -/
syntax "ram_bound" (" [" term,+ "]")? : tactic

/-- Take a paired structural step and discharge the resulting arithmetic
where possible. Other obligations remain in the order of the structural step. -/
syntax "ram_source_bounds" (" using " "[" term,+ "]")? (" simp " "[" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_bound) => close #[]
  | `(tactic| ram_bound [$hints,*]) => close hints.getElems
  | `(tactic| ram_source_bounds) => step #[] #[]
  | `(tactic| ram_source_bounds using [$certs,*]) => step certs.getElems #[]
  | `(tactic| ram_source_bounds simp [$hints,*]) => step #[] hints.getElems
  | `(tactic| ram_source_bounds using [$certs,*] simp [$hints,*]) =>
    step certs.getElems hints.getElems

end Ram.LanguageCompiler.BoundArithmetic
