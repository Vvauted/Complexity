/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.Invocation
import Complexity.Language.Tactic.Guard
import Lean.Elab.Tactic

/-!
# Extract the observations of a successful invocation

`source_trace success` decomposes a successful source equation or a body
`TotalWP` proof. Reads and writes retain the actual heap. Calls yield exact
child equations and remain opaque. Use `calls [first, second]` to name
those equations in order. The original success remains available. No
machine or pricing facts are required or produced.
-/

namespace Complexity.Language.SourceTrace

open Lean Meta Elab Tactic

/-- Source observations passed to a client of the decomposition. -/
abbrev Finish := Array Lean.Expr → TacticM Unit

private structure Config where
  ctx : MkSimpContextResult
  names : Array Ident
  finish : Finish

/-- Apply a WP equivalence at the exact input, inferring its parameters
from the left hand side before projecting a consequence. -/
private def project (rule : Name) (proof : Lean.Expr) : MetaM Lean.Expr := do
  let law := mkConst rule
  let (args, _, raw) ← forallMetaTelescope (← inferType law)
  let_expr Iff lhs _ := ← whnf raw
    | throwError "expected an equivalence in {rule}"
  unless ← isDefEq lhs (← inferType proof) do
    throwError "cannot invert this execution with {rule}"
  let fact ← mkAppM ``Iff.mp #[mkAppN law args, proof]
  instantiateMVars fact

/-- Reduce only generated coordinates and Boolean tests. The next
operation continues with the original typed semantics. -/
private def record (cfg : Config) (name : Name) (proof : Lean.Expr) :
    TacticM Lean.Expr := withMainContext do
  let type ← instantiateMVars (← inferType proof)
  let (r, _) ← Meta.simp type cfg.ctx.ctx cfg.ctx.simprocs
  let proof ← r.mkEqMP proof
  let (id, next) ← (← getMainGoal).note name proof (some r.expr)
  replaceMainGoal [next]
  return mkFVar id

private def named (name : Name) : TacticM Lean.Expr := withMainContext do
  let some decl := (← getLCtx).findFromUserName? name
    | throwError "missing continuation of a source observation"
  return decl.toExpr

/-- Eliminate the existential only in the current branch. Neither the
returned heap nor the result is shared with a sibling path. -/
private def unpack (proof : Lean.Expr) (first : Name) (second : Option Name) :
    TacticM Lean.Expr := withMainContext do
  let data := mkIdent (← mkFreshUserName `traceStep)
  let value := mkIdent (← mkFreshUserName first)
  let term ← Term.exprToSyntax proof
  if let some second := second then
    let other := mkIdent (← mkFreshUserName second)
    evalTactic (← `(tactic| obtain ⟨$value:ident, $other:ident, $data:ident⟩ := $term))
  else
    evalTactic (← `(tactic| obtain ⟨$value:ident, $data:ident⟩ := $term))
  named data.getId

private def event? (stmt : Lean.Expr) : Option (Name × Name × Option Name) := do
  match stmt.getAppFn.constName? with
  | some ``Stmt.read => return (``TotalWP.read_iff, `loaded, none)
  | some ``Stmt.write => return (``TotalWP.write_iff, `storedHeap, none)
  | some ``Stmt.readNode => return (``TotalWP.readNode_iff, `headValue, some `tailValue)
  | some ``Stmt.slice => return (``TotalWP.slice_iff, `view, none)
  | _ => none

private def silent? (stmt : Lean.Expr) : Option Name :=
  match stmt.getAppFn.constName? with
  | some ``Stmt.letPrim => some ``TotalWP.letPrim_iff
  | some ``Stmt.seq => some ``TotalWP.seq_iff
  | some ``Stmt.ret => some ``TotalWP.ret_iff
  | some ``Stmt.skip => some ``TotalWP.skip_iff
  | some ``Stmt.assign => some ``TotalWP.assign_iff
  | some ``Stmt.alloc => some ``TotalWP.alloc_iff
  | some ``Stmt.consNode => some ``TotalWP.consNode_iff
  | _ => none

private def finish (cfg : Config) (calls : Array Lean.Expr) (proof : Lean.Expr) :
    TacticM Unit := withMainContext do
  let head ← withReducible (whnf (← inferType proof))
  if head.isAppOf ``And then
    discard <| record cfg (← mkFreshUserName `returned) (← mkAppM ``And.left #[proof])
    discard <| record cfg (← mkFreshUserName `finalState) (← mkAppM ``And.right #[proof])
  else
    discard <| record cfg (← mkFreshUserName `sourcePost) proof
  withMainContext do cfg.finish calls

/-- Open only the body of the selected invocation. A loop or another
unsupported form stays as a named WP assumption. -/
private partial def walk (cfg : Config) (calls : Array Lean.Expr)
    (proof : Lean.Expr) : TacticM Unit := withMainContext do
  checkSystem "source_trace"
  let type ← instantiateMVars (← inferType proof)
  let some wp ← whnfUntil type ``TotalWP | return ← finish cfg calls proof
  let_expr TotalWP _ _ _ _ code _ _ state := wp
    | throwError "expected a total source predicate"
  let stmt ← whnf code
  if let some rule := silent? stmt then
    return ← walk cfg calls (← project rule proof)
  if let some (rule, first, second) := event? stmt then
    let pair ← unpack (← project rule proof) first second
    return ← withMainContext do
      let obs ← mkAppM ``And.left #[pair]
      discard <| record cfg (← mkFreshUserName `access) obs
      walk cfg calls (← mkAppM ``And.right #[pair])
  if stmt.isAppOf ``Stmt.call then
    let pair ← unpack (← mkAppM ``TotalWP.call_success #[proof]) `callValue (some `callHeap)
    return ← withMainContext do
      let name ← match cfg.names[calls.size]? with
        | some id => do
          if ((← getLCtx).findFromUserName? id.getId).isSome then
            throwErrorAt id "this name is already in use"
          pure id.getId
        | none => mkFreshUserName `callEq
      let eq ← record cfg name (← mkAppM ``And.left #[pair])
      walk cfg (calls.push eq) (← mkAppM ``And.right #[pair])
  if stmt.isAppOf ``Stmt.ite then
    let atom := stmt.getAppArgs[3]!
    if let some (yes, h) ← observing? (SourceGuard.select cfg.ctx (← getMainGoal) atom state) then
      let rule := if yes then ``TotalWP.branch_on_true else ``TotalWP.branch_on_false
      return ← walk cfg calls (← mkAppM rule #[proof, h])
    let test ← mkAppM ``TotalWP.branch_outcome #[proof]
    let split ← Term.exprToSyntax test
    let alt := mkIdent (← mkFreshUserName `observedBranch)
    evalTactic (← `(tactic| rcases ($split) with $alt:ident | $alt:ident))
    let goals ← getUnsolvedGoals
    let mut next := []
    for g in goals do
      setGoals [g]
      g.withContext do
        let pair ← named alt.getId
        discard <| record cfg (← mkFreshUserName `decision) (← mkAppM ``And.left #[pair])
        walk cfg calls (← mkAppM ``And.right #[pair])
      next := next ++ (← getUnsolvedGoals)
    setGoals next
    return
  let (_, g) ← (← getMainGoal).note (← mkFreshUserName `remainingWP) proof (some wp)
  replaceMainGoal [g]
  withMainContext do cfg.finish calls

/-- Accept only an exact success or a proved total body. An equation about
the returned value alone gives no information about reached effects. -/
def body (success : Lean.Expr) : MetaM Lean.Expr := do
  let type ← instantiateMVars (← inferType success)
  if (← whnfUntil type ``TotalWP).isSome then return success
  let some (_, lhs, rhs) := type.consumeMData.eq?
    | throwError "expected a successful source evaluation or a TotalWP proof"
  let some call ← whnfUntil lhs ``Program.eval
    | throwError "expected the evaluation of a source function"
  let_expr Program.eval _ pg fn args heap := call | failure
  let_expr Part.some _ result := rhs | throwError "expected a terminating source result"
  let_expr Prod.mk _ _ value final := result | throwError "expected a result and final heap"
  let_expr Except.ok _ _ out := value | throwError "a fault is not a successful invocation"
  mkAppOptM ``TotalWP.of_eval_at
    #[none, some pg, some fn, some args, some heap, some out, some final, some success]

/-- Run a continuation once per observed branch. Only child equations
extracted from this particular invocation are supplied to the client. -/
def extract (success : Lean.Expr) (names : Array Ident) (done : Finish) : TacticM Unit :=
    withoutRecover <| focus <| withMainContext do
  if success.hasMVar then throwError "supply the parameters of the source execution"
  let start ← body success
  walk ⟨← SourceGuard.rules, names, done⟩ #[] start

/-- Recover successful observations in program order from one invocation. -/
syntax "source_trace " term:max (&"calls" "[" ident,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| source_trace $success $[calls [$ids,*]]?) => withMainContext do
    let proof ← instantiateMVars (← elabTerm success none)
    extract proof (ids.map (·.getElems) |>.getD #[]) (fun _ => pure ())

end Complexity.Language.SourceTrace
