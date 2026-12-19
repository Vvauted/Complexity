/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Realization.Coverage
import Complexity.Computability.Ram.Compiler.Language.Realization.RangeTactic

/-!
# Checking word ranges from a concrete entry

`ram_source_ranges_at` follows static calls in the selected table, including
both branches and all continuations. It checks a finite cover even for cycles.
`ram_source_some_width` infers one sufficient width for the same cover.
Neither tactic gives a termination guarantee.
-/

namespace Ram.LanguageCompiler.RangeTactic

open Lean Meta Elab Tactic
open Complexity.Language

private theorem ofList {signatures : List Signature} (w : Nat)
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length)
    (slots : List (Fin signatures.length)) (entry : fn ∈ slots)
    (check : ∀ i ∈ slots, RangePreserving w (program.body i) ∧
      (program.body i).CallsWithin (· ∈ slots)) :
    RangeClosedAt w program fn :=
  ⟨(· ∈ slots), entry, check⟩

/-- Keep the predicate abstract so each membership leaf exposes a direct call.
Use the definition of coverage as the only traversal of source syntax. -/
private partial def callees (included prop : Lean.Expr) : MetaM (List Lean.Expr) := do
  let p ← whnf prop
  if p.isConstOf ``True then return []
  if p.isAppOf ``And then
    return (← callees included p.appFn!.appArg!) ++ (← callees included p.appArg!)
  if p.isApp && p.appFn! == included then return [p.appArg!]
  throwError "ram_source_ranges_at: cannot reduce static call coverage\n{p}"

private def cover (program fn : Lean.Expr) : MetaM (Array (Nat × Lean.Expr)) := do
  let ty ← inferType fn
  withLocalDeclD `included (← mkArrow ty (mkSort .zero)) fun included => do
    let mut pending := [fn]
    let mut seen : Array (Nat × Lean.Expr) := #[]
    repeat
      let i :: rest := pending | break
      pending := rest
      let value ← reduce (← mkAppM ``Fin.val #[i])
      let some slot ← getNatValue? value |
        throwError "ram_source_ranges_at: expected a concrete function slot, got {i}"
      if seen.any (·.1 == slot) then continue
      seen := seen.push (slot, i)
      let body ← mkAppM ``Complexity.Language.Program.body #[program, i]
      let prop ← mkAppM ``Stmt.CallsWithin #[included, body]
      pending := (← callees included prop) ++ pending
    return seen

private def checkCover (args : Array Lean.Expr) (slots : Array (Nat × Lean.Expr)) :
    TacticM Unit := do
  let list ← mkListLit (← inferType args[3]!) (slots.toList.map Prod.snd)
  let proof := mkApp (mkAppN (mkConst ``ofList) args) list
  replaceMainGoal (← (← getMainGoal).apply proof)
  evalTactic (← `(tactic| exact List.Mem.head _))
  for (slot, _) in slots do
    evalTactic (← `(tactic| refine List.forall_mem_cons.mpr ⟨⟨?_, ?_⟩, ?_⟩))
    checkBody slot
    focus do
      evalTactic (← `(tactic|
        repeat' first
          | exact True.intro
          | apply And.intro
          | exact List.Mem.head _
          | apply List.Mem.tail))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "ram_source_ranges_at: could not verify call coverage at slot {slot}"
  evalTactic (← `(tactic| simp only [List.not_mem_nil, false_implies, implies_true]))

/-- Infer a call-closed cover for `RangeClosedAt w program fn` and check the
range fragment at every included slot. Literal bounds can use local hypotheses. -/
elab "ram_source_ranges_at" : tactic => focus do withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``RangeClosedAt 4 do
    throwError "expected RangeClosedAt w program fn"
  let args := target.getAppArgs
  checkCover args (← cover args[2]! args[3]!)

/-- Inspect the literal goals at an arbitrary width. Only the number escapes
this pass; the concrete cover proof checks every bound again. -/
private def inferWidth (program : Lean.Expr) (slots : Array (Nat × Lean.Expr)) :
    TacticM Nat := withoutModifyingState do
  withLocalDeclD `width (mkConst ``Nat) fun w => do
    let mut largest := 0
    for (slot, i) in slots do
      let body ← mkAppM ``Complexity.Language.Program.body #[program, i]
      let prop ← mkAppM ``RangePreserving #[w, body]
      setGoals [(← mkFreshExprSyntheticOpaqueMVar prop).mvarId!]
      splitBody slot
      for goal in ← getUnsolvedGoals do
        let target := (← instantiateMVars (← goal.getType)).consumeMData
        let lhs := target.appFn!.appArg!
        let some n ← getNatValue? (← whnf lhs) |
          throwError "ram_source_some_width: symbolic literal {lhs} in function slot {slot}; \
            supply a width and prove its bounds with ram_source_ranges_at"
        largest := max largest n
    return largest.log2 + 1

/-- Prove `∃ w, RangeClosedAt w program fn` from the reachable static literals.
Choose at least one bit, including when no literals occur. For symbolic literals
use an explicit witness and `ram_source_ranges_at`. -/
elab "ram_source_some_width" : tactic => focus do withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Exists 2 && target.appFn!.appArg!.isConstOf ``Nat do
    throwError "expected ∃ w, RangeClosedAt w program fn"
  let p := target.appArg!
  unless p.isLambda do
    throwError "expected ∃ w, RangeClosedAt w program fn"
  let body := p.bindingBody!.consumeMData
  unless body.isAppOfArity ``RangeClosedAt 4 do
    throwError "expected ∃ w, RangeClosedAt w program fn"
  let args := body.getAppArgs
  unless args[1]!.consumeMData == mkBVar 0 &&
      !args[2]!.hasLooseBVars && !args[3]!.hasLooseBVars do
    throwError "expected ∃ w, RangeClosedAt w program fn"
  let slots ← cover args[2]! args[3]!
  let width ← inferWidth args[2]! slots
  evalTactic (← `(tactic| refine ⟨$(quote width), ?_⟩))
  checkCover (args.set! 1 (mkNatLit width)) slots
  unless (← getUnsolvedGoals).isEmpty do
    throwError "ram_source_some_width: incomplete cover proof"

end Ram.LanguageCompiler.RangeTactic
