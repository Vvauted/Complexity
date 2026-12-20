/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellHistory
import Complexity.Language.Heap.FrameRead
import Complexity.Language.Heap.FrameRules
import Complexity.Language.Heap.Tactic
import Complexity.Language.Tactic.Observations

/-!
# Framing through local heap effects

`heap_frame` follows successful writes, allocations, exact prefixes and
supplied frames at their actual endpoints. It uses local arithmetic to
prove separation or identify an explicit `Array.set` through an alias.
For a `Heap.read` equality the search uses successful writes and frames
at the observed heap. A singleton effect with a read of the changed cell
can supply a conditional value for another view of the same type.
Pass local proof records with `heap_frame using [facts]`.
An absolute cell frame may be used at a larger footprint when an inclusion
or equality justifies it. Unions of allowed cells need no disjointness.
`heap_frame_steps` exposes residual obligations for manual proofs.

Import `Complexity.Language.Heap.Tactic` for just `buffer_frame`.
-/

namespace Complexity.Language

namespace FrameAutomation

open Lean Meta Elab Tactic

/-- Add arithmetic consequences only in the local proof of a side condition. -/
private def bounds : TacticM Unit := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.isAppOf ``Buffer.Contents then
      let h ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| (
        have := Buffer.Contents.size_eq $h
        have rooted := Buffer.Valid.rooted (Buffer.Contents.valid $h)
        unfold Buffer.Rooted at rooted)))
    else if type.isAppOf ``Buffer.Valid then
      let h ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| (
        have rooted := Buffer.Valid.rooted $h
        unfold Buffer.Rooted at rooted)))
    else if type.isAppOf ``Buffer.Rooted then
      let h ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| (have rooted := $h; unfold Buffer.Rooted at rooted)))
    else if let some (_, lhs, rhs) := type.eq? then
      if lhs.isAppOf ``Heap.write && rhs.isAppOf ``Except.ok then
        let h ← Term.exprToSyntax decl.toExpr
        evalTactic (← `(tactic| have := Heap.write_bounds $h))
      else if lhs.isAppOf ``Heap.alloc && rhs.isAppOf ``Prod.mk then
        let h ← Term.exprToSyntax decl.toExpr
        evalTactic (← `(tactic| have := Heap.alloc_bounds $h))
      else if lhs.isAppOf ``Buffer.slice && rhs.isAppOf ``Except.ok then
        let h ← Term.exprToSyntax decl.toExpr
        evalTactic (← `(tactic| have := Buffer.slice_bounds $h))

/-- A supplied subframe may be charged to a larger footprint. Try the
whole inclusion first, then descend only through explicit unions. This
does not unfold a client's footprint or guess a missing inclusion. -/
private partial def inclusion : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let_expr HasSubset.Subset _ _ small large := target | failure
  if ← tryTactic (evalTactic (← `(tactic| first
      | assumption
      | exact Set.Subset.rfl
      | (apply Eq.subset; first | assumption | (symm; assumption))))) then return
  if small.isAppOf ``Union.union then
    if ← tryTactic (do
        evalTactic (← `(tactic| apply Set.union_subset))
        for g in ← getGoals do
          setGoals [g]
          inclusion) then return
  if large.isAppOf ``Union.union then
    if ← tryTactic (do
        evalTactic (← `(tactic| refine Set.Subset.trans ?_ Set.subset_union_left))
        inclusion) then return
    evalTactic (← `(tactic| refine Set.Subset.trans ?_ Set.subset_union_right))
    inclusion
  else failure

/-- A write preserves every valid descriptor, even when the contents
overlap. Only trace incoming writes at the required heap. The user's
read equation and its object and cell premises remain separate. -/
private partial def validity (seen : ExprSet := {}) : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let_expr Buffer.Valid _ _ heap := target | failure
  if target.hasMVar || seen.contains heap then failure
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    unless type.isAppOf ``Buffer.Contents && !type.hasMVar do continue
    let valid ← mkAppM ``Buffer.Contents.valid #[decl.toExpr]
    unless ← withNewMCtxDepth (isDefEq (← inferType valid) target) do continue
    let h ← Term.exprToSyntax decl.toExpr
    evalTactic (← `(tactic| exact Buffer.Contents.valid $h))
    return
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.hasMVar then continue
    let some (_, lhs, rhs) := type.eq? | continue
    unless lhs.isAppOf ``Heap.write && rhs.isAppOf ``Except.ok do continue
    unless ← withReducible (isDefEq rhs.appArg! heap) do continue
    let h ← Term.exprToSyntax decl.toExpr
    if ← tryTactic (do
        evalTactic (← `(tactic| refine Buffer.Valid.write ?_ $h))
        validity (seen.insert heap)) then return
  failure

private def side : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``Buffer.Valid then return ← validity
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  if target.isAppOf ``HasSubset.Subset then
    if ← tryTactic inclusion then return
  if target.isAppOf ``Buffer.Disjoint then
    if ← tryTactic (evalTactic (← `(tactic| (apply Buffer.Disjoint.symm; assumption)))) then
      return
    evalTactic (← `(tactic| simp only [Buffer.Disjoint, Set.Ico_disjoint_Ico]))
  if target.isAppOf ``Ne && target.appArg!.isAppOf ``Prod.mk then
    -- Expose pair inequality before reducing component equalities.
    evalTactic (← `(tactic| simp only [Ne, Prod.mk.injEq]))
  bounds
  evalTactic (← `(tactic| (
    try simp only [Set.subset_def, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_union,
      Set.mem_Ico,
      Prod.mk.injEq, Heap.alloc_object, Heap.alloc_offset, Heap.alloc_length,
      true_and, and_true, true_or, or_true, or_false, false_or]
    all_goals (intros; omega)
    done)))

/-- Read after a physical effect. The observation can be an error when
the rule preserves all outcomes. Borrowed frames only transfer successes. -/
private def readHeap? (target : Expr) : Option Expr := do
  let (_, lhs, _) ← target.consumeMData.eq?
  let lhs := lhs.consumeMData
  guard (lhs.isAppOfArity ``Heap.read 4)
  return lhs.getAppArgs[0]!

private def readSteps (finish : Expr) : TacticM (Array (TSyntax `tactic)) := do
  let mut rules := #[]
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := type.eq? then
      unless lhs.isAppOf ``Heap.write && rhs.isAppOf ``Except.ok do continue
      unless ← withReducible <| isDefEq rhs.appArg! finish do continue
      let h ← Term.exprToSyntax decl.toExpr
      rules := rules.push (← `(tactic| exact Heap.read_write $h))
      rules := rules.push (← `(tactic|
        refine Eq.trans (Heap.read_write_of_type_ne $h
          (by first | assumption | (apply Ne.symm; assumption) | decide)) ?_))
      rules := rules.push (← `(tactic|
        refine Eq.trans (Heap.read_write_of_disjoint $h ?_) ?_))
      rules := rules.push (← `(tactic|
        refine Eq.trans (Heap.read_write_of_ne_location $h ?_) ?_))
      rules := rules.push (← `(tactic|
        refine Heap.read_write_alias $h ?_ ?_ ?_ ?_))
    else if type.isAppOf ``Heap.PreservesOutside then
      unless ← withReducible <| isDefEq type.appArg! finish do continue
      let h ← Term.exprToSyntax decl.toExpr
      rules := rules.push (← `(tactic|
        refine Eq.trans (Heap.PreservesOutside.read_eq $h _ _ ?_) ?_))
    else if type.isAppOf ``Buffer.PreservesOutside then
      unless ← withReducible <| isDefEq type.appArg! finish do continue
      let h ← Term.exprToSyntax decl.toExpr
      rules := rules.push (← `(tactic| refine Buffer.PreservesOutside.read $h ?_ ?_))
      rules := rules.push (← `(tactic| refine Buffer.PreservesOutside.read_of_miss $h ?_ ?_))
  return rules

/-- Match incoming edges at the actual heap endpoint. Rules can produce
a predecessor observation and local conditions in either order. -/
private def steps (target : Expr) : TacticM (Array (TSyntax `tactic)) := do
  if let some finish := readHeap? target then return ← readSteps finish
  let contents := target.isAppOf ``Buffer.Contents
  let borrowed := target.isAppOf ``Buffer.PreservesOutside
  let finish := if contents then target.appFn!.appArg! else target.appArg!
  let mut rules := #[]
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := type.eq? then
      unless lhs.isAppOf ``Heap.write || lhs.isAppOf ``Heap.alloc do continue
      let some result := rhs.getAppArgs.back? | continue
      unless ← withReducible <| isDefEq finish result do continue
      if lhs.isAppOf ``Heap.write && rhs.isAppOf ``Except.ok then
        let h ← Term.exprToSyntax decl.toExpr
        if contents then
          if target.appArg!.isAppOf ``Array.set then
            rules := rules.push (← `(tactic|
              refine Buffer.Contents.write_alias ?_ $h ?_ _ ?_))
          rules := rules.push (← `(tactic|
            refine Buffer.Contents.write_of_disjoint ?_ $h
              (by first | assumption | apply Buffer.Disjoint.symm; assumption)))
          rules := rules.push (← `(tactic| refine Buffer.Contents.write_of_miss ?_ $h ?_))
        else if borrowed then
          rules := rules.push (← `(tactic|
            refine Buffer.PreservesOutside.trans ?_ (Buffer.PreservesOutside.write_cell $h ?_)))
        else
          rules := rules.push (← `(tactic|
            refine Heap.PreservesOutside.trans ?_ (Heap.PreservesOutside.write $h ?_)))
      else if lhs.isAppOf ``Heap.alloc && rhs.isAppOf ``Prod.mk then
        let h ← Term.exprToSyntax decl.toExpr
        if contents then
          rules := rules.push (← `(tactic| exact Heap.contents_of_alloc $h))
          rules := rules.push (← `(tactic|
            refine Buffer.Contents.mono_prefix ?_ (Heap.prefix_of_alloc $h)))
        else if borrowed then
          rules := rules.push (← `(tactic| refine Buffer.PreservesOutside.trans ?_
            (Buffer.PreservesOutside.of_prefix (Heap.prefix_of_alloc $h))))
    else if type.isAppOf ``List.IsPrefix then
      let h ← Term.exprToSyntax decl.toExpr
      if contents then
        rules := rules.push (← `(tactic| refine Buffer.Contents.mono_prefix ?_ $h))
      else if borrowed then
        rules := rules.push (← `(tactic|
          refine Buffer.PreservesOutside.trans ?_ (Buffer.PreservesOutside.of_prefix $h)))
    else if type.isAppOf ``Buffer.PreservesOutside then
      unless ← withReducible <| isDefEq finish type.appArg! do continue
      let h ← Term.exprToSyntax decl.toExpr
      if contents then
        rules := rules.push (← `(tactic|
          refine Buffer.PreservesOutside.contents $h ?_ ?_))
      else if borrowed then
        if ← withReducible <| isDefEq target.appFn!.appFn! type.appFn!.appFn! then
          rules := rules.push (← `(tactic| refine Buffer.PreservesOutside.trans ?_ $h))
        else
          rules := rules.push (← `(tactic|
            refine Buffer.PreservesOutside.trans ?_ (Buffer.PreservesOutside.mono $h ?_ ?_)))
    else if type.isAppOf ``Heap.PreservesOutside then
      unless ← withReducible <| isDefEq finish type.appArg! do continue
      let h ← Term.exprToSyntax decl.toExpr
      if contents then
        rules := rules.push (← `(tactic| refine Heap.PreservesOutside.contents $h ?_ ?_))
      else if !borrowed then
        if ← withNewMCtxDepth <| withReducible <|
            isDefEq target.appFn!.appFn!.appArg! type.appFn!.appFn!.appArg! then
          rules := rules.push (← `(tactic| refine Heap.PreservesOutside.trans ?_ $h))
        else
          rules := rules.push (← `(tactic| refine Heap.PreservesOutside.trans ?_
            (Heap.PreservesOutside.mono $h ?_)))
  if contents then
    rules := rules.push (← `(tactic| apply Buffer.Contents.alloc))
  else if borrowed then
    rules := rules.push (← `(tactic| refine Buffer.PreservesOutside.trans ?_
      (Buffer.PreservesOutside.of_prefix (Heap.objects_prefix_alloc _ _ _))))
  return rules

private def isFrame (type : Expr) : Bool :=
  let type := type.consumeMData
  (readHeap? type).isSome || type.isAppOf ``Buffer.Contents || type.isAppOf ``Buffer.PreservesOutside ||
    type.isAppOf ``Heap.PreservesOutside

/-- A caller asking for open goals should see obligations on a connected
chain before a guess about a missing intermediate effect. -/
private inductive Residual where
  | closed
  | conditions
  | prefixGoal
  deriving BEq

/-- Search backwards through the supplied effects. Process side conditions before
following another edge. Repeated targets stop cycles from reflexive frames. -/
private partial def visit (mode : Residual) (seen : List Expr) : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  if (readHeap? target).isSome then
    if ← tryTactic (evalTactic (← `(tactic| rfl))) then return
  else if target.isAppOf ``Buffer.PreservesOutside then
    if ← tryTactic (evalTactic (← `(tactic| exact Buffer.PreservesOutside.refl _ _))) then return
  else if target.isAppOf ``Heap.PreservesOutside then
    if ← tryTactic (evalTactic (← `(tactic| exact Heap.PreservesOutside.refl _ _))) then return
  else if target.isAppOf ``Buffer.Contents then
    if ← tryTactic (evalTactic (← `(tactic| exact Heap.alloc_contents _ _ _))) then return
  if seen.contains target then failure
  for rule in ← steps target do
    if ← tryTactic (do
      evalTactic rule
      let mut rest := []
      let mut previous := []
      for g in ← getGoals do
        if isFrame (← instantiateMVars (← g.getType)) then
          previous := g :: previous
        else
          setGoals [g]
          unless ← tryTactic side do
            if mode == .closed then failure
            rest := g :: rest
      for g in previous do
        setGoals [g]
        visit mode (target :: seen)
        rest := rest ++ (← getGoals)
      setGoals rest.reverse) then return
  unless mode == .prefixGoal do failure

/-- Use exactly the known prior for a predecessor obligation. Do not
call `heap_frame` on a new value from inside conditional discovery. -/
private def carryOne (heap prior : Expr) : TacticM Unit := withMainContext do
  let before ← instantiateMVars (← inferType prior)
  for rule in ← readSteps heap do
    if ← tryTactic (focusAndDone do
      evalTactic rule
      for g in ← getUnsolvedGoals do
        setGoals [g]
        let goal ← instantiateMVars (← g.getType)
        if (readHeap? goal).isSome then
          unless ← isDefEq before goal do failure
          g.assign prior
          setGoals []
        else side) then return
  failure

/-- Try a determined payload at this read. Only assignments made to the
temporary goal may be used. Keep auxiliary theorems generated by a
successful arithmetic proof, but roll back every failed attempt. -/
private def proveRead? (read value : Expr) (prior? : Option Expr := none) : TacticM (Option Expr) := do
  let_expr Except err α := (← inferType read) | return none
  let saved ← Lean.Elab.Tactic.saveState
  let goals ← getGoals
  try
    let result ← withNewMCtxDepth do
      let rhs ← mkAppOptM ``Except.ok #[some err, some α, some value]
      let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq read rhs)
      setGoals [g.mvarId!]
      let attempt := match prior? with
        | some prior => carryOne read.getAppArgs[0]! prior
        | none => visit .closed []
      unless ← tryTactic (focusAndDone attempt) do return none
      let proof ← instantiateMVars g
      return if proof.hasMVar then none else some proof
    if result.isNone then saved.restore else setGoals goals
    return result
  catch ex =>
    saved.restore
    throw ex

/-- Chain real effects at the demanded address. This fallback also
handles ordinary read-preserving frames between conditional changes. -/
private def history? (read : Expr) : TacticM (Option (Expr × Expr)) := withNewMCtxDepth do
  CellHistory.deriveWith? read fun op value prior => proveRead? op value (some prior)

/-- In the absence of a known miss the value may be conditional on
the physical addresses. Never instantiate a caller's open goal data. -/
private def conditional : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.hasMVar then failure
  let some (_, read, rhs) := target.eq? | failure
  unless rhs.isAppOf ``Except.ok do failure
  let some (_, h) ← history? read | failure
  unless ← withNewMCtxDepth (isDefEq target (← inferType h)) do failure
  (← getMainGoal).assign h
  replaceMainGoal []

private def run (leave : Bool) : TacticM Unit := withoutRecover <| focus do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``Buffer.Disjoint then
    side
  else if isFrame target then
    unless ← tryTactic (visit .closed []) do
      if (readHeap? target).isSome && (← tryTactic conditional) then return
      unless leave do
        throwError "heap_frame failed. Use heap_frame_steps to see the obligations."
      unless ← tryTactic (visit .conditions []) do visit .prefixGoal []
  else
    throwError "expected a read, contents, disjointness or frame goal"

/-- Find a successful read by framing a known value. Candidates are
successful stores of the same kind and earlier observations at the same
view and index. No candidate is returned without the full equality at
the requested heap. The caller supplies the actual, determined read. -/
def framedRead? (read : Expr) : TacticM (Option (Expr × Expr)) := withMainContext do
  let read := (← instantiateMVars read).consumeMData
  let_expr Heap.read _ kind view index := read | return none
  if read.hasMVar || read.hasLooseBVars then return none
  let mut seen : ExprSet := {}
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.hasMVar then continue
    let some (_, lhs, rhs) := type.eq? | continue
    let_expr Except.ok _ _ result := rhs | continue
    let lhs := lhs.consumeMData
    let value ← if lhs.isAppOfArity ``Heap.write 5 then do
        unless ← withNewMCtxDepth (isDefEq kind lhs.getAppArgs[1]!) do continue
        pure lhs.appArg!
      else do
        let_expr Heap.read _ otherKind otherView otherIndex := lhs | continue
        unless ← withNewMCtxDepth (isDefEq kind otherKind <&&>
            isDefEq view otherView <&&> isDefEq index otherIndex) do continue
        pure result
    if seen.contains value then continue
    seen := seen.insert value
    if let some proof ← proveRead? read value then return some (value, proof)
  history? read

/-- Close a read, contents, disjointness or frame goal using local effects and arithmetic.
Fails if a premise is missing. -/
elab "heap_frame" : tactic => run false

/-- Supply proofs or bundles of proof fields explicitly. -/
elab "heap_frame" " using " "[" hints:term,+ "]" : tactic => withoutRecover <| focus do
  for hint in hints.getElems do Observations.exposeFacts hint (proofOnly := true)
  run false

/-- Follow local effects backwards. Prefer a connected chain with unresolved side
conditions before leaving an unknown predecessor effect as a goal. -/
elab "heap_frame_steps" : tactic => run true

end FrameAutomation

end Complexity.Language
