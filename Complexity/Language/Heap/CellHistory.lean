/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellObservation
import Lean.Meta.AppBuilder

/-!
# Recovering a read across possibly aliasing single-cell changes

The reader supplies a typed view and an index. An earlier successful
read at that address establishes the range. At each intervening heap
a successful observation at the affected physical cell supplies the
new value. If equality of the addresses is unknown, the result retains
the conditional. A frame alone cannot identify the new value.
-/

namespace Complexity.Language.CellHistory

open Lean Meta

private structure Read where
  proof : Lean.Expr
  heap : Lean.Expr
  view : Lean.Expr
  index : Lean.Expr
  value : Lean.Expr

private structure Edge where
  proof : Lean.Expr
  initial : Lean.Expr
  finish : Lean.Expr

private structure Context where
  reads : Array Read := #[]
  edges : Array Edge := #[]

/-- All values in the history concern the same cell type. A successful
write supplies both pieces of evidence at its own endpoints. -/
private def collect (kind : Lean.Expr) : MetaM Context := do
  let mut ctx : Context := {}
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let t := (← instantiateMVars decl.type).consumeMData.headBeta.consumeMData
    if t.hasMVar then continue
    let h := decl.toExpr
    if t.isAppOfArity ``Heap.PreservesOutside 3 then
      let_expr Heap.PreservesOutside allowed initial finish := t | continue
      if allowed.consumeMData.isAppOf ``Singleton.singleton then
        ctx := { ctx with edges := ctx.edges.push ⟨h, initial, finish⟩ }
      continue
    let some (_, op, rhs) := t.eq? | continue
    let_expr Except.ok _ _ v := rhs.consumeMData | continue
    let op := op.consumeMData
    if op.isAppOfArity ``Heap.read 4 then
      let_expr Heap.read heap ty view index := op | continue
      if ← isDefEq kind ty then
        ctx := { ctx with reads := ctx.reads.push ⟨h, heap, view, index, v⟩ }
    else if op.isAppOfArity ``Heap.write 5 then
      let_expr Heap.write initial ty view index value := op | continue
      if ← isDefEq kind ty then
        let frame ← mkAppM ``Heap.PreservesOutside.write_singleton #[h]
        let now ← mkAppM ``Heap.read_write #[h]
        ctx := { reads := ctx.reads.push ⟨now, v, view, index, value⟩
                 edges := ctx.edges.push ⟨frame, initial, v⟩ }
  return ctx

/-- Reuse a direct observation before exploring earlier heaps. Only
the library's read-after-cell theorem can bridge the current transition. -/
private partial def follow (ctx : Context) (heap view index : Lean.Expr)
    (visited : List Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if visited.contains heap then return none
  for r in ctx.reads do
    if ← isDefEq r.heap heap <&&> isDefEq r.view view <&&> isDefEq r.index index then
      return some (r.value, r.proof)
  for edge in ctx.edges do
    unless ← isDefEq edge.finish heap do continue
    if ← isDefEq edge.initial heap then continue
    let some (_, prior) ← follow ctx edge.initial view index (heap :: visited) | continue
    for now in ctx.reads do
      unless ← isDefEq now.heap heap do continue
      let some h ← observing? <|
          mkAppM ``Heap.PreservesOutside.read_after_cell #[edge.proof, now.proof, prior]
        | continue
      let h ← instantiateMVars h
      if h.hasMVar then continue
      let some (_, _, rhs) := (← inferType h).eq? | continue
      let_expr Except.ok _ _ value := rhs | continue
      return some (value, h)
  return none

/-- A conditional value is useful both when proving a read equation
and when the caller has yet to instantiate the reader's contract. -/
def derive? (read : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) :=
    withNewMCtxDepth do
  let read := (← instantiateMVars read).consumeMData
  let_expr Heap.read heap kind view index := read | return none
  if read.hasMVar || read.hasLooseBVars then return none
  let ctx ← collect kind
  follow ctx heap view index []

end Complexity.Language.CellHistory
