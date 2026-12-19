/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.PathReady
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadBound
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Complexity.Language.Heap.FrameRules

/-!
# Word checks along successful source paths

`arena_path` composes fixed-cursor readiness rules. It introduces the
actual branch tests and access equations, reuses checked stores
and read bounds and normalizes word checks locally.
Remaining path certificates and mathematical inequalities are ordinary
goals. A path certificate neither establishes success nor estimates time.
-/

namespace Ram.LanguageCompiler.PathTactic

open Lean Meta Elab Tactic

/-- Select by the public statement constructors. Do not inspect callees. -/
private def rule? (stmt : Lean.Expr) : MetaM (Option Name) := do
  let stmt ← whnf stmt
  match stmt.getAppFn.constName? with
  | some ``Complexity.Language.Stmt.skip => return some ``PathReady.skip
  | some ``Complexity.Language.Stmt.ret => return some ``PathReady.ret
  | some ``Complexity.Language.Stmt.assign => return some ``PathReady.assign
  | some ``Complexity.Language.Stmt.letPrim => return some ``PathReady.letPrim
  | some ``Complexity.Language.Stmt.ite => return some ``PathReady.ite
  | some ``Complexity.Language.Stmt.read => return some ``PathReady.read
  | some ``Complexity.Language.Stmt.write => return some ``PathReady.write
  | some ``Complexity.Language.Stmt.seq =>
    let_expr Complexity.Language.Stmt.seq _ _ _ head _ := stmt | return none
    let head ← whnf head
    if head.isAppOf ``Complexity.Language.Stmt.assign then return some ``PathReady.seq_assign
    if head.isAppOf ``Complexity.Language.Stmt.write then return some ``PathReady.seq_write
    return none
  | _ => return none

private def keep (hint : Name) (proof : Lean.Expr) : TacticM Unit := withMainContext do
  let name ← mkFreshUserName hint
  let goal ← (← getMainGoal).assert name (← inferType proof) proof
  let (_, goal) ← goal.intro name
  replaceMainGoal [goal]

/-- Reduce one new hypothesis, never the program or the other hypotheses. -/
private def observe (name : Name) : TacticM Unit := do
  let h := mkIdent name
  let loc ← `(Lean.Parser.Tactic.location| at $h:ident)
  Tactic.normalizeSourceCoordinates #[``decide_eq_true_eq, ``decide_eq_false_iff_not,
    ``Bool.false_eq_true, ``Bool.true_eq_false] (some loc)
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let some decl := (← getLCtx).findFromUserName? name | return
      let some (_, lhs, rhs) := decl.type.eq? | return
      unless rhs.isAppOf ``Except.ok do return
      if lhs.isAppOf ``Complexity.Language.Heap.read then
        let index ← mkAppM ``Complexity.Language.Heap.read_index_lt_length #[decl.toExpr]
        let bounds ← ReadFacts.deriveAll decl.toExpr
        keep `indexBound index
        for bound in bounds do keep `readBound bound
      else if lhs.isAppOf ``Complexity.Language.Heap.write then
        keep `accessBounds (← mkAppM ``Complexity.Language.Heap.write_bounds #[decl.toExpr])

private def enter (domain : Lean.Expr) : TacticM Unit := withMainContext do
  let fact ← isProp domain
  let name ← mkFreshUserName (if fact then `observed else `loaded)
  let (_, goal) ← (← getMainGoal).intro name
  replaceMainGoal [goal]
  if fact then observe name

/-- Only the range leaf is normalized. Arithmetic never guesses a price or
a frame and does not unfold an opaque application-specific predicate. -/
private def range : TacticM Unit := do
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  if ← tryTactic (evalTactic (← `(tactic|
      (apply ValueFits.bool_of_pos; assumption)))) then return
  Tactic.normalizeSourceCoordinates #[``PrimFits, ``ValueFits, ``and_true, ``true_and]
  unless (← getUnsolvedGoals).isEmpty do
    evalTactic (← `(tactic|
      (repeat' apply And.intro) <;> first
        | assumption
        | exact True.intro
        | exact Nat.two_pow_pos _
        | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption))
        | omega
        | read_bound
        | skip))

/-- Match the same goal after metadata insertion, a local abbreviation,
or a head beta redex. Do not unfold the conditional readiness judgment. -/
private def currentTarget : TacticM Lean.Expr := withMainContext do
  let type := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if type.isAppOf ``PathReady || type.isAppOf ``ArenaReady then return type
  return (← withReducible (whnf type)).consumeMData

private def applyRule (name : Name) : TacticM Unit :=
  liftMetaTactic fun goal => do goal.apply (← mkConstWithFreshMVarLevels name)

/-- Reuse the checked word range at the following state. No unsolved
word premise is inserted as a hypothesis. Keep other goals in order. -/
private def shareCheck : TacticM Unit := do
  let tail := (← getUnsolvedGoals).reverse
  let continuation :: value :: earlier := tail | return
  setGoals [value]
  range
  let residual ← getUnsolvedGoals
  setGoals [continuation]
  if residual.isEmpty then
    let proof ← instantiateMVars (mkMVar value)
    unless proof.hasMVar do keep `checkedValue proof
  setGoals (earlier.reverse ++ residual ++ (← getUnsolvedGoals))

/-- All recursion follows the premises of a selected semantic rule.
An unsupported statement stays at its original abstraction boundary. -/
private partial def walk : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if target.isAppOf ``PathReady then
    let_expr PathReady _ _ _ _ _ _ _ stmt _ _ := target | return
    let some rule ← rule? stmt | return
    applyRule rule
    if rule == ``PathReady.seq_write then shareCheck
  else if let .forallE _ domain _ _ := target then
    enter domain
  else if target.isAppOf ``And then
    applyRule ``And.intro
    if target.appArg!.isAppOf ``PathReady then shareCheck
  else
    return ← range
  Tactic.onGoals walk

/-- Prove word safety from a path certificate or for an existing successful
execution. Missing success evidence remains a separate obligation. -/
elab "arena_path" : tactic => withoutRecover <| focus do
  let target ← currentTarget
  if target.isAppOf ``ArenaReady then
    applyRule ``PathReady.at_exec
    Tactic.onGoals do
      let ty ← currentTarget
      if ty.isAppOf ``PathReady then walk
      else evalTactic (← `(tactic| first | exact True.intro | assumption | skip))
  else if target.isAppOf ``PathReady then
    walk
  else
    throwError "arena_path expects PathReady or a fixed-cursor ArenaReady goal"

end Ram.LanguageCompiler.PathTactic
