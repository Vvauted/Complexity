/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.FrameRead
import Complexity.Language.Heap.FrameRules
import Complexity.Language.Heap.Tactic

/-!
# Framing through local heap effects

`heap_frame` follows successful writes, allocations, exact prefixes and
supplied frames at their actual endpoints. It uses local arithmetic to
prove separation or identify an explicit `Array.set` through an alias.
For a `Heap.read` equality the search uses successful writes and frames
at the observed heap. Pass local proof records with `heap_frame using [facts]`.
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
    let type := decl.type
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

private def side : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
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
    let type := decl.type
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
        rules := rules.push (← `(tactic| refine Heap.PreservesOutside.trans ?_ $h))
  if contents then
    rules := rules.push (← `(tactic| apply Buffer.Contents.alloc))
  else if borrowed then
    rules := rules.push (← `(tactic| refine Buffer.PreservesOutside.trans ?_
      (Buffer.PreservesOutside.of_prefix (Heap.objects_prefix_alloc _ _ _))))
  return rules

private def isFrame (type : Expr) : Bool :=
  (readHeap? type).isSome || type.isAppOf ``Buffer.Contents || type.isAppOf ``Buffer.PreservesOutside ||
    type.isAppOf ``Heap.PreservesOutside

/-- Search backwards through the supplied effects. Process side conditions before
following another edge. Repeated targets stop cycles from reflexive frames. -/
private partial def visit (leave : Bool) (seen : List Expr) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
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
            unless leave do failure
            rest := g :: rest
      for g in previous do
        setGoals [g]
        visit leave (target :: seen)
        rest := rest ++ (← getGoals)
      setGoals rest.reverse) then return
  unless leave do failure

private def run (leave : Bool) : TacticM Unit := withoutRecover <| focus do
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOf ``Buffer.Disjoint then
    side
  else if isFrame target then
    unless ← tryTactic (visit false []) do
      if leave then visit true []
      else throwError "heap_frame failed. Use heap_frame_steps to see the obligations."
  else
    throwError "expected a read, contents, disjointness or frame goal"

/-- Close a read, contents, disjointness or frame goal using local effects and arithmetic.
Fails if a premise is missing. -/
elab "heap_frame" : tactic => run false

/-- Explicit hints make a fact and its immediate propositional fields
available to the search. Avoid destructing unrelated local hypotheses. -/
private def exposeFacts (hint : TSyntax `term) : TacticM Unit := withMainContext do
  let proof ← elabTerm hint none
  let type ← instantiateMVars (← inferType proof)
  unless ← isProp type do
    throwErrorAt hint "expected a proof or a record of proofs"
  let mut facts := #[proof]
  if let some name := type.getAppFn.constName? then
    if isStructure (← getEnv) name then
      for field in getStructureFields (← getEnv) name do
        let fact ← mkProjection proof field
        if ← isProp (← inferType fact) then
          facts := facts.push fact
  for fact in facts do
    let (_, next) ← (← getMainGoal).note (← mkFreshUserName `frameFact) fact
    replaceMainGoal [next]

/-- Supply proofs or bundles of proof fields explicitly. -/
elab "heap_frame" " using " "[" hints:term,+ "]" : tactic => withoutRecover <| focus do
  for hint in hints.getElems do exposeFacts hint
  run false

/-- Follow local effects backwards and leave unresolved frame conditions as goals. -/
elab "heap_frame_steps" : tactic => run true

end FrameAutomation

end Complexity.Language
