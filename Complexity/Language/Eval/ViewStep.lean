/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.ViewHistory

/-!
# Supplying a current view for one buffer access

The read and write specifications share a dependent pair of witnesses.
`view_access` tries local facts first. If the current view is missing,
it may derive one by transporting an earlier observation through checked
cell updates. The continuation always uses the chosen heap and contents.
-/

namespace Complexity.Language

private theorem accessOfContents {kind : CellTy} {xs : Buffer kind} {h : Heap}
    {i : Nat} {K : (a : Array (CellValue kind)) → i < a.size → Prop}
    {a : Array (CellValue kind)} (seen : xs.Contents h a) (hi : i < a.size)
    (next : K a hi) :
    ∃ b : Array (CellValue kind), ∃ hj : i < b.size, xs.Contents h b ∧ K b hj :=
  ⟨a, hi, seen, next⟩

open Lean Meta Elab Tactic

/-- Extract the buffer and heap from the two existential binders of the
generated access condition. Neither may depend on the requested witnesses. -/
private def accessTarget? (goal : Expr) : Option (Expr × Expr) := do
  let body ← existential? goal
  let result ← existential? body
  guard (result.isAppOfArity ``And 2)
  let seen := result.appFn!.appArg!.consumeMData
  guard (seen.isAppOfArity ``Buffer.Contents 4)
  let args := seen.getAppArgs
  let xs := args[1]!
  let heap := args[2]!
  guard (!xs.hasLooseBVars && !heap.hasLooseBVars)
  return (xs, heap)
where
  existential? (p : Expr) : Option Expr := do
    let p := p.consumeMData
    guard (p.isAppOfArity ``Exists 2)
    let pred := p.appArg!.consumeMData
    guard pred.isLambda
    return pred.bindingBody!.consumeMData

/-- Preserve the residual postcondition, trying the bound on the current
array, the size before recorded stores, then the actual buffer length. -/
private def tryView (proof : Expr) : TacticM Bool := do
  let seen ← Term.exprToSyntax proof
  tryTactic (evalTactic (← `(tactic| (
    refine accessOfContents $seen ?_ ?_
    solve
    | assumption
    | (repeat' first | rw [Array.size_set] | rw [Buffer.size_afterStore]); assumption
    | rw [Buffer.Contents.size_eq $seen]; assumption))))

/-- Supply the contents and index proof for one generated read or write.
Use an observation at the requested heap and a local bound on the array
size (possibly before a set) or the buffer length. Leave only the instantiated
continuation on success, and fail if no such pair is available. -/
elab "view_access" : tactic => withoutRecover <| focus <| withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (xs, heap) := accessTarget? target |
    throwError "expected an array, its index bound and a buffer contents observation"
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail || !decl.type.isAppOf ``Buffer.Contents then continue
    if ← tryView decl.toExpr then return
  if let some proof ← ViewHistory.derive? xs heap then
    -- Keep the derived observation available for the actual write continuation.
    let (id, next) ← (← getMainGoal).note (← mkFreshUserName `currentView) proof
    replaceMainGoal [next]
    if ← next.withContext (tryView (mkFVar id)) then return
  throwError "view_access requires a matching buffer observation and index bound"

end Complexity.Language
