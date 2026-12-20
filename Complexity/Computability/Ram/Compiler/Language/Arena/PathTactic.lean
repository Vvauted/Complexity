/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.PathReady
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTrace
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadBound
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Complexity.Language.Heap.FrameRules

/-!
# Word checks along successful source paths

`arena_path` composes fixed-cursor readiness rules. It introduces the
actual branch tests and access equations, reuses checked stores
and read bounds and normalizes word checks locally. At entry it also
makes the size equality of each supplied buffer observation available.
Remaining path certificates and mathematical inequalities are ordinary
goals. A path certificate neither establishes success nor estimates time.
Use `set_option trace.Complexity.arenaPath true` to see rule applications,
range phases and local goal counts. These are elaboration diagnostics.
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

/-- Derive one size equality for each observation at entry. Exposing a
size does not transport the observation or recover contents after a store. -/
private def entrySizes : TacticM Unit := liftMetaTactic fun initial => initial.withContext do
  let context ← getLCtx
  let mut known : ExprSet := {}
  for decl in context do
    if !decl.isImplementationDetail then known := known.insert decl.type.consumeMData
  let mut goal := initial
  for decl in context do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    unless type.isAppOf ``Complexity.Language.Buffer.Contents && !type.hasExprMVar do continue
    let h ← mkAppM ``Complexity.Language.Buffer.Contents.size_eq #[decl.toExpr]
    let size := (← inferType h).consumeMData
    if known.contains size then continue
    known := known.insert size
    let (_, next) ← goal.note (← mkFreshUserName `viewSize) h
    goal := next
  return [goal]

/-- Compile the fixed simplification set once per invocation. It contains
only global declarations. Do not collect assumptions from a branch or
copy simplification results between different local contexts. -/
private def prepare : TacticM MkSimpContextResult := withMainContext do
  let rules := Tactic.sourceCoordinateRules ++ #[``PrimFits, ``ValueFits, ``and_true, ``true_and,
    ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Bool.false_eq_true, ``Bool.true_eq_false]
  let names ← rules.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent name):ident)
  let stx ← `(tactic| simp (config := { failIfUnchanged := false }) only [$names,*])
  mkSimpContext stx false

private def normalize (rules : MkSimpContextResult) (hyp? : Option FVarId := none) :
    TacticM Unit := liftMetaTactic fun goal => do
  let (result, _) ← simpGoal goal rules.ctx (simprocs := rules.simprocs)
    (simplifyTarget := hyp?.isNone) (fvarIdsToSimp := hyp?.toArray)
  return result.toList.map Prod.snd

/-- Reduce one new hypothesis, never the program or the other hypotheses. -/
private def observe (rules : MkSimpContextResult) (name : Name) (id : FVarId) : TacticM Unit := do
  measure "premise" (normalize rules (some id))
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let some decl := (← getLCtx).findFromUserName? name | return
      let some (_, lhs, rhs) := decl.type.eq? | return
      unless rhs.isAppOf ``Except.ok do return
      if lhs.isAppOf ``Complexity.Language.Heap.read then
        let index ← mkAppM ``Complexity.Language.Heap.read_index_lt_length #[decl.toExpr]
        let bounds ← measure "observations" (ReadFacts.deriveAll decl.toExpr)
        keep `indexBound index
        for bound in bounds do keep `readBound bound
      else if lhs.isAppOf ``Complexity.Language.Heap.write then
        keep `accessBounds (← mkAppM ``Complexity.Language.Heap.write_bounds #[decl.toExpr])

private def enter (rules : MkSimpContextResult) (domain : Lean.Expr) : TacticM Unit :=
  withMainContext do
    let fact ← isProp domain
    let name ← mkFreshUserName (if fact then `observed else `loaded)
    let (id, goal) ← (← getMainGoal).intro name
    replaceMainGoal [goal]
    if fact then observe rules name id

private def solveLeaf : TacticM Unit := do
  if ← measure "elementary" (tryTactic (evalTactic (← `(tactic| first
      | assumption
      | exact True.intro
      | exact Nat.two_pow_pos _
      | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption)))))) then return
  if ← measure "arithmetic" (tryTactic (evalTactic (← `(tactic| omega)))) then return
  discard <| measure "history" (tryTactic (evalTactic (← `(tactic| read_bound))))

/-- Only the range leaf is normalized. Arithmetic never guesses a price or
a frame and does not unfold an opaque application-specific predicate. -/
private def range (rules : MkSimpContextResult) : TacticM Unit := do
  if ← measure "assumption" (tryTactic (evalTactic (← `(tactic| assumption)))) then return
  if ← measure "boolean" (tryTactic (evalTactic (← `(tactic|
      (apply ValueFits.bool_of_pos; assumption))))) then return
  measure "normalize" (normalize rules)
  unless (← getUnsolvedGoals).isEmpty do
    measure "split" (evalTactic (← `(tactic| repeat' apply And.intro)))
    Tactic.onGoals solveLeaf

/-- Match the same goal after metadata insertion, a local abbreviation,
or a head beta redex. Do not unfold the conditional readiness judgment. -/
private def currentTarget : TacticM Lean.Expr := withMainContext do
  let type := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if type.isAppOf ``PathReady || type.isAppOf ``ArenaReady then return type
  return (← withReducible (whnf type)).consumeMData

private def applyRule (name : Name) : TacticM Unit :=
  measure s!"apply.{name}" <| liftMetaTactic fun goal => do
    goal.apply (← mkConstWithFreshMVarLevels name)

/-- Reuse the checked word range at the following state. No unsolved
word premise is inserted as a hypothesis. Keep other goals in order. -/
private def shareCheck (rules : MkSimpContextResult) : TacticM Unit := do
  let tail := (← getUnsolvedGoals).reverse
  let continuation :: value :: earlier := tail | return
  setGoals [value]
  range rules
  let residual ← getUnsolvedGoals
  setGoals [continuation]
  if residual.isEmpty then
    let proof ← instantiateMVars (mkMVar value)
    unless proof.hasMVar do keep `checkedValue proof
  setGoals (earlier.reverse ++ residual ++ (← getUnsolvedGoals))

/-- Normalize only the right-hand side of a newly installed primitive.
The prior state, including its actual heap, and the continuation are
shared intact. An unknown state or binding needs no conversion. -/
private def reduceBinding (rules : MkSimpContextResult) : TacticM Unit :=
  liftMetaTactic fun goal => do
    let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta.consumeMData
    let_expr PathReady _ _ _ _ _ _ _ _ entry cursor := target | return [goal]
    let entry := entry.consumeMData
    let binding : Lean.Expr × (Lean.Expr → Lean.Expr) ←
      if entry.isAppOfArity ``Complexity.Language.State.cons 4 then
        pure (entry.appFn!.appArg!, fun v => mkApp2 entry.appFn!.appFn! v entry.appArg!)
      else if entry.isAppOfArity ``Complexity.Language.State.set 5 then
        pure (entry.appArg!, fun v => mkApp entry.appFn! v)
      else
        return [goal]
    let (value, rebuild) := binding
    unless value.isAppOf ``Complexity.Language.Prim.eval do return [goal]
    let (result, _) ← Meta.dsimp value rules.ctx rules.simprocs
    if result == value then return [goal]
    unless ← withNewMCtxDepth (isDefEq value result) do return [goal]
    let updated := mkApp2 target.appFn!.appFn! (rebuild result) cursor
    return [← goal.replaceTargetDefEq updated]

/-- Return true only after a structural step. Unsupported statements
and residual range checks stay at their original boundary. -/
private def step (compact : Bool) (rules : MkSimpContextResult) : TacticM Bool := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if target.isAppOf ``PathReady then
    let_expr PathReady _ _ _ _ _ _ _ stmt _ _ := target | return false
    let some rule ← measure "dispatch" (rule? stmt) | return false
    if compact then measure "binding" (reduceBinding rules)
    applyRule rule
    if rule == ``PathReady.seq_write then shareCheck rules
  else if let .forallE _ domain _ _ := target then
    enter rules domain
  else if target.isAppOf ``And then
    applyRule ``And.intro
    if target.appArg!.isAppOf ``PathReady then shareCheck rules
  else
    range rules
    return false
  return true

/-- Visit premises in source order. End each local elaboration context
before starting the next one, including through long binding chains. -/
private def walk (compact : Bool) (rules : MkSimpContextResult) : TacticM Unit := do
  entrySizes
  let mut work ← getUnsolvedGoals
  let mut remaining := #[]
  while !work.isEmpty do
    let goal :: tail := work | break
    work := tail
    if ← goal.isAssigned then continue
    setGoals [goal]
    if ← step compact rules then
      work := (← getUnsolvedGoals) ++ work
    else
      remaining := remaining ++ (← getUnsolvedGoals).toArray
  setGoals remaining.toList

/-- Prove word safety from a path certificate or for an existing successful
execution. Missing success evidence remains a separate obligation. -/
private def checkPath (compact : Bool) : TacticM Unit := withoutRecover <| focus do
  let target ← currentTarget
  if target.isAppOf ``ArenaReady then
    applyRule ``PathReady.at_exec
    Tactic.onGoals do
      let ty ← currentTarget
      if ty.isAppOf ``PathReady then walk compact (← measure "prepare" prepare)
      else evalTactic (← `(tactic| first | exact True.intro | assumption | skip))
  else if target.isAppOf ``PathReady then
    walk compact (← measure "prepare" prepare)
  else
    throwError "arena_path expects PathReady or a fixed-cursor ArenaReady goal"

elab "arena_path" : tactic => checkPath false

/-- Also reduce primitive right-hand sides as new bindings enter the path. -/
elab "arena_path" " +reduceBindings" : tactic => checkPath true

end Ram.LanguageCompiler.PathTactic
