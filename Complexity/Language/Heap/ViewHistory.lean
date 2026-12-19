/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.UpdatedView
import Lean.Meta.AppBuilder

/-!
# Recovering a buffer observation from local cell updates

Search backwards from the requested heap. Each usable edge supplies a
forward proof transformation independent of the predecessor's array.
-/

namespace Complexity.Language.ViewHistory

open Lean Meta

/-- Expose the exact miss premise before choosing the reader's array. -/
private theorem missRule {τ σ : CellTy} {writer : Buffer τ} {h finish : Heap}
    {a : Array (CellValue τ)} {i : Nat} {hi : i < a.size} {v : CellValue τ}
    (update : writer.CellUpdate h finish a i hi v) (xs : Buffer σ)
    (miss : writer.object ≠ xs.object ∨ writer.offset + i < xs.offset ∨
      xs.offset + xs.length ≤ writer.offset + i)
    {b : Array (CellValue σ)} (seen : xs.Contents h b) : xs.Contents finish b :=
  update.contents_of_miss miss seen

private def localProof? (target : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    unless type.getAppFn == target.getAppFn do continue
    if ← isDefEq type target then return some decl.toExpr
  return none

private abbrev Transfer := Expr → MetaM Expr

private def transfer? (xs kind update : Expr) (args : Array Expr) :
    MetaM (Option Transfer) := do
  let writer := args[1]!
  let forward ← mkAppM ``Buffer.Disjoint #[writer, xs]
  let mut separated ← localProof? forward
  if separated.isNone then
    if let some rev ← localProof? (← mkAppM ``Buffer.Disjoint #[xs, writer]) then
      separated := some (← mkAppM ``Buffer.Disjoint.symm #[rev])
  if let some sep := separated then
    return some fun seen => mkAppM ``Buffer.CellUpdate.contents_of_disjoint #[update, sep, seen]
  let rule ← mkAppM ``missRule #[update, xs]
  let premise ← inferType rule
  if let some miss ← localProof? premise.bindingDomain! then
    return some fun seen => mkAppM' rule #[miss, seen]
  if ← isDefEq args[0]! kind then
    return some fun seen => mkAppM ``Buffer.CellUpdate.contents_after #[update, seen]
  return none

/-- Return a proof of `xs.Contents heap a` for a concrete array expression
`a`. Prefer a direct observation. Cross a write of another cell kind only
with local separation or a proof that the destination misses the reader. -/
def derive? (xs heap : Expr) : MetaM (Option Expr) := withNewMCtxDepth <| withReducible do
  let type ← whnf (← inferType xs)
  unless type.isAppOfArity ``Buffer 1 do return none
  let mut observations := #[]
  let mut updates := #[]
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let prop := (← instantiateMVars decl.type).consumeMData
    if prop.isAppOfArity ``Buffer.Contents 4 then
      let args := prop.getAppArgs
      if ← isDefEq xs args[1]! then
        observations := observations.push (args[2]!, decl.toExpr)
    else if prop.isAppOfArity ``Buffer.CellUpdate 8 then
      updates := updates.push (decl.toExpr, prop.getAppArgs)
  if observations.isEmpty then return none
  -- Each update can contribute only its initial heap. Queue each heap once,
  -- even when several paths merge or an update has identical endpoints.
  let mut queue : Array (Expr × List Transfer) := #[(heap, [])]
  for n in [:updates.size + 1] do
    let some (current, path) := queue[n]? | break
    for (atHeap, seen) in observations do
      if ← isDefEq current atHeap then
        return some (← path.foldlM (fun proof step => step proof) seen)
    for (update, args) in updates do
      unless ← isDefEq current args[3]! do continue
      let previous := args[2]!
      if ← queue.anyM (fun entry => isDefEq previous entry.1) then continue
      let some step ← transfer? xs type.appArg! update args | continue
      queue := queue.push (previous, step :: path)
  return none

end Complexity.Language.ViewHistory
