/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellObservation
import Complexity.Language.Heap.FrameRead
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
  initial : Lean.Expr
  finish : Lean.Expr
  /-- A certified singleton change. Other edges require a proof of preservation. -/
  change? : Option Lean.Expr

private structure Context where
  reads : Array Read := #[]
  edges : Array Edge := #[]

/-- All values in the history concern the same cell type. A successful
write supplies both pieces of evidence at its own endpoints. -/
private def collect (kind : Lean.Expr) (frames : Bool) : MetaM Context := do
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
        ctx := { ctx with edges := ctx.edges.push ⟨initial, finish, some h⟩ }
      else if frames then
        ctx := { ctx with edges := ctx.edges.push ⟨initial, finish, none⟩ }
      continue
    if frames && t.isAppOf ``Buffer.PreservesOutside then
      ctx := { ctx with edges := ctx.edges.push ⟨t.appFn!.appArg!, t.appArg!, none⟩ }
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
                 edges := ctx.edges.push ⟨initial, v, some frame⟩ }
      else if frames then
        ctx := { ctx with edges := ctx.edges.push ⟨initial, v, none⟩ }
  return ctx

private abbrev Observation := Lean.Expr × Lean.Expr

private def lookup (ctx : Context) (heap view index : Lean.Expr) :
    MetaM (Option Observation) := do
  for r in ctx.reads do
    if ← isDefEq r.heap heap <&&> isDefEq r.view view <&&> isDefEq r.index index then
      return some (r.value, r.proof)
  return none

private def incoming (edge : Edge) (heap : Lean.Expr) : MetaM Bool := do
  if !(← isDefEq edge.finish heap) then return false
  return !(← isDefEq edge.initial heap)

private def changed (ctx : Context) (heap frame prior : Lean.Expr) :
    MetaM (Option Observation) := do
  for now in ctx.reads do
    unless ← isDefEq now.heap heap do continue
    let some h ← observing? <|
        mkAppM ``Heap.PreservesOutside.read_after_cell #[frame, now.proof, prior]
      | continue
    let h ← instantiateMVars h
    if h.hasMVar then continue
    let some (_, _, rhs) := (← inferType h).eq? | continue
    let_expr Except.ok _ _ value := rhs | continue
    return some (value, h)
  return none

/-- Check one transition at a time. Preservation must establish the
same value at the new heap. Only a proved singleton effect can
instead introduce a conditional. No recursive framing of guessed
values is needed. -/
private partial def follow {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (ctx : Context) (heap view index : Lean.Expr) (visited : List Lean.Expr)
    (keep : Lean.Expr → Lean.Expr → Lean.Expr → m (Option Lean.Expr)) :
    m (Option Observation) := do
  if visited.contains heap then return none
  if let some hit ← lookup ctx heap view index then return some hit
  for edge in ctx.edges do
    unless ← incoming edge heap do continue
    let some (value, prior) ← follow ctx edge.initial view index (heap :: visited) keep | continue
    if let some h ← keep heap value prior then return some (value, h)
    if let some frame := edge.change? then
      if let some next ← changed ctx heap frame prior then return some next
  return none

/-- Run with a one-step frame prover. The callback receives the
requested read at an intermediate heap, the previous payload, and
the proof of its preceding observation. It must return a proof of
this new read with the same payload or decline the step. -/
def deriveWith? {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (read : Lean.Expr) (preserve : Lean.Expr → Lean.Expr → Lean.Expr → m (Option Lean.Expr))
    (frames := true) : m (Option (Lean.Expr × Lean.Expr)) := do
  let read := (← (instantiateMVars read : MetaM Lean.Expr)).consumeMData
  let_expr Heap.read heap kind view index := read | return none
  if read.hasMVar || read.hasLooseBVars then return none
  let ctx ← collect kind frames
  follow ctx heap view index [] fun current value prior =>
    preserve (mkApp4 (mkConst ``Heap.read) current kind view index) value prior

/-- A conditional value is useful both when proving a read equation
and when the caller has yet to instantiate the reader's contract. -/
def derive? (read : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) :=
    withNewMCtxDepth do
  deriveWith? read (fun _ _ _ => pure none) false

end Complexity.Language.CellHistory
