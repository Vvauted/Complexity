/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadFacts
import Complexity.Language.Heap.ReadPredicate

/-!
# Numeric ranges through typed stores

A successful load after a store may observe either the old cell or
the replacement. Follow the actual heap history and prove the same
range in either case. For a proved miss only the earlier read matters.
-/

namespace Ram.LanguageCompiler.ReadBound

open Lean Meta Elab Tactic

/-- Keep declarations used by a completed proof. In particular, arithmetic
solvers may return references to fresh auxiliary theorems. Rolling back
the whole environment on success would leave dangling constants in the
term. Isolate metavariable assignments and the temporary goal list on
both paths. A miss or exception also restores the original environment. -/
private def isolateProof (search : TacticM (Option Lean.Expr)) :
    TacticM (Option Lean.Expr) := do
  let saved ← Lean.Elab.Tactic.saveState
  let goals ← getGoals
  try
    let some result ← withNewMCtxDepth search
      | saved.restore; return none
    setGoals goals
    return some result
  catch ex =>
    saved.restore
    throw ex

/-- Run a local side proof in isolation. A failed search must not
assign a caller's metavariables or introduce an unresolved side goal. -/
private def prove? (target : Lean.Expr) (action : TacticM Unit) :
    TacticM (Option Lean.Expr) := isolateProof do
  let proof ← mkFreshExprSyntheticOpaqueMVar target
  setGoals [proof.mvarId!]
  unless ← tryTactic action do return none
  unless (← getUnsolvedGoals).isEmpty do return none
  let result ← instantiateMVars proof
  return if result.hasMVar then none else some result

private def arithmetic? (target : Lean.Expr) (facts : Array Lean.Expr := #[]) :
    TacticM (Option Lean.Expr) := do
  for proof in facts do
    if ← isDefEq (← inferType proof) target then return some proof
  prove? target do
    for fact in facts do
      let name ← mkFreshUserName `observedBound
      let goal ← (← getMainGoal).assert name (← inferType fact) fact
      let (_, goal) ← goal.intro name
      setGoals [goal]
    evalTactic (← `(tactic| first | assumption | omega))

private def miss? (target : Lean.Expr) : TacticM (Option Lean.Expr) :=
  prove? target do
    evalTactic (← `(tactic| first
      | assumption
      | (apply Or.inl; first | assumption | (apply Ne.symm; assumption) | decide)
      | (apply Or.inr; apply Or.inl; first
          | assumption
          | (apply Complexity.Language.Buffer.Disjoint.symm; assumption))
      | (apply Or.inr; apply Or.inr; first
          | assumption
          | (simp only [Ne, Prod.mk.injEq]; omega))))

private structure Edge where
  before : Lean.Expr
  after : Lean.Expr
  kind : Lean.Expr
  written : Lean.Expr

private def edges : MetaM (Array Edge) := do
  let mut writes := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let prop := (← instantiateMVars d.type).consumeMData
    if prop.hasMVar then continue
    let some (_, lhs, rhs) := prop.eq? | continue
    let_expr Complexity.Language.Heap.write before kind _ _ _ := lhs | continue
    let_expr Except.ok _ _ after := rhs | continue
    writes := writes.push ⟨before, after, kind, d.toExpr⟩
  return writes.reverse

/-- Recurse only on a predecessor heap. On a possible hit the previous
read is a local premise of the semantic rule, never an unconditional
claim about the earlier contents. -/
private partial def follow (writes : Array Edge) (seen : List Lean.Expr)
    (heap loaded predicate target : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let facts ← ReadFacts.deriveAll loaded
  unless facts.isEmpty do
    if let some proof ← arithmetic? target facts then return some proof
  for edge in writes do
    unless ← withReducible (isDefEq edge.after heap) do continue
    if ← (heap :: seen).anyM (fun h => withReducible (isDefEq h edge.before)) then continue
    let next := follow writes (heap :: seen) edge.before
    if ← isDefEq edge.kind (mkConst ``Complexity.Language.CellTy.nat) then
      let rule ← mkAppM ``Complexity.Language.Heap.read_write_pred #[predicate, edge.written, loaded]
      let check := (← inferType rule).bindingDomain!.headBeta
      if let some fits ← arithmetic? check then
        let hitRule ← mkAppM ``Complexity.Language.Heap.read_write_pred_hit
          #[predicate, edge.written, loaded, fits]
        let hitType := (← inferType hitRule).bindingDomain!
        let hit? ← prove? hitType do
          evalTactic (← `(tactic| first
            | rfl
            | assumption
            | (apply Prod.ext <;> first | rfl | assumption | omega)))
        if let some hit := hit? then return some (mkApp hitRule hit)
        let step := mkApp rule fits
        let prior := (← inferType step).bindingDomain!.bindingDomain!
        let result ← withLocalDeclD `priorRead prior fun earlier => do
          let some p ← next earlier predicate target | return none
          return some (mkApp step (← mkLambdaFVars #[earlier] p))
        if result.isSome then return result
        -- The miss rule would require the same unsupported predecessor.
        continue
    let rule ← mkAppM ``Complexity.Language.Heap.read_before_of_miss #[edge.written, loaded]
    if let some miss ← miss? (← inferType rule).bindingDomain! then
      if let some p ← next (mkApp rule miss) predicate target then return some p
  return none

/-- Prove a strict natural bound for the payload of an actual read.
Only evidence from the same view at connected heap endpoints is used. -/
def derive? (loaded target : Lean.Expr) : TacticM (Option Lean.Expr) :=
    isolateProof do
  let target := (← instantiateMVars target).consumeMData
  unless target.isAppOfArity ``LT.lt 4 || target.isAppOfArity ``Nat.lt 2 do return none
  let read := (← instantiateMVars (← inferType loaded)).consumeMData
  if read.hasMVar || target.hasMVar then return none
  let some (_, lhs, rhs) := read.eq? | return none
  let_expr Complexity.Language.Heap.read heap kind _ _ := lhs | return none
  let_expr Except.ok _ _ value := rhs | return none
  unless ← isDefEq kind (mkConst ``Complexity.Language.CellTy.nat) do return none
  unless ← isDefEq target.appFn!.appArg! value do return none
  let body := mkApp2 target.appFn!.appFn! (mkBVar 0) target.appArg!
  let cell := mkApp (mkConst ``Complexity.Language.CellValue) kind
  let pred := mkLambda `v .default cell body
  let some proof ← follow (← edges) [] heap loaded pred target | return none
  let result ← instantiateMVars proof
  if result.hasMVar then return none
  return some result

/-- Transfer a bound from a local array observation or universal read
contract to a loaded natural value, including across checked writes. -/
elab "read_bound" : tactic => withoutRecover <| withMainContext do
  let goal ← getMainGoal
  let target := (← goal.getType).consumeMData.headBeta.consumeMData
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some proof ← derive? decl.toExpr target then
      goal.assign proof
      replaceMainGoal []
      return
  throwError "read_bound needs a matching successful read, a prior bound and evidence for each intervening store"

end Ram.LanguageCompiler.ReadBound
