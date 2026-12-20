/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.ViewHistory
import Complexity.Language.Tactic.Guard
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases

/-!
# Obtaining a successful store at the current heap

`heap_write h.write xs i x as next written updated` obtains the actual
successor heap, a successful write and a current snapshot. The snapshot
for this step comes from direct contents or from an earlier observation
transported through local cell updates. Only the requested writer needs
to be recovered. An update may describe a changed overlapping view.
-/

namespace Complexity.Language.SourceStore

open Lean Meta Elab Tactic

/-- The size of a stored array is unchanged. An author may instead
provide a bound in terms of the length of the actual observed view. -/
def indexBound (seen index array : Lean.Expr) : TacticM Lean.Expr := do
  let bound ← mkLT index (← mkAppM ``Array.size #[array])
  let goals ← getGoals
  try
    withNewMCtxDepth do
      let proof ← mkFreshExprSyntheticOpaqueMVar bound
      let view ← Term.exprToSyntax seen
      setGoals [proof.mvarId!]
      focusAndDone <| evalTactic (← `(tactic|
        first
        | assumption
        | (rw [Buffer.Contents.size_eq $view]; assumption)
        | ((repeat' first | rw [Array.size_set] | rw [Buffer.size_afterStore]);
           first | assumption | omega)
        | (rw [Buffer.Contents.size_eq $view]; omega)))
      let h ← instantiateMVars proof
      if h.hasMVar then failure
      return h
  catch _ =>
    throwError "missing index bound for the current write{indentExpr bound}"
  finally
    setGoals goals

/-- Recover names hidden by a typed projection without expanding an
array or a heap model in the resulting equation. -/
private def asVariable (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.isFVar then return e
  let reduced ← whnf e
  return if reduced.isFVar then reduced else e

/-- Use a real write existence theorem. A cell update alone is never
interpreted as an execution of a store. -/
def obtainWrite (op : Lean.Expr) (finish written updated : Ident) :
    TacticM Unit := withMainContext do
  let op := (← instantiateMVars op).consumeMData
  let_expr Heap.write heap _ xs index value := op
    | throwError "expected a typed Heap.write operation"
  if op.hasMVar || op.hasLooseBVars then
    throwError "the heap, view, index and payload must be determined"
  let some seen ← ViewHistory.derive? (← asVariable xs) (← asVariable heap)
    | throwError "no contents for {xs} at the reached heap{indentExpr heap}"
  let type ← instantiateMVars (← inferType seen)
  let_expr Buffer.Contents _ _ _ array := type | failure
  let bound ← indexBound seen (← asVariable index) array
  let spec ← mkAppM ``Buffer.Contents.write_exists #[seen, bound, value]
  let proof ← Term.exprToSyntax spec
  let view ← Term.exprToSyntax seen
  let update := mkIdent (← mkFreshUserName `cellUpdate)
  evalTactic (← `(tactic|
    (obtain ⟨$finish:ident, $written:ident, $updated:ident⟩ := $proof
     have $update:ident := Buffer.CellUpdate.of_write $view $written:ident)))

/-- Derive the next heap, the successful equation and the updated
writer contents. Provide a bound and a current or recoverable view. -/
elab "heap_write " operation:term " as " finish:ident written:ident updated:ident :
    tactic => withoutRecover <| focus <| withMainContext do
  let op ← elabTerm operation none
  obtainWrite op finish written updated

end Complexity.Language.SourceStore
