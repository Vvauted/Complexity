/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.AccessTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ChoiceTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ScopeTotal

/-!
# Follow successful source effects in a measured proof

An existing totality certificate selects the actual access and its
continuation. A local heap representation supplies read ranges at its
own heap and width. The author supplies remaining word bounds and the
resource comparison. The simpler `ram_source_arena_step` remains
available where a proof needs to stop before an effect.
-/

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

/-- Retain the source postcondition on the same measured return. The cost
is a core bound. No function initialization or external invocation is added. -/
theorem observe {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {Γ : List Ty} {result : Ty}
    {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {w limit depth cursor last bound : Nat}
    {normal : Complexity.Language.State Γ → Prop}
    {returned : Value result → Complexity.Language.State Γ → Prop}
    (total : TotalWP program stmt normal returned entry)
    (measured : ArenaReturns program w limit depth stmt entry cursor last bound) :
    ArenaMeasured program w limit depth stmt
      (fun finish control final steps => ∃ value, control = .returned value ∧
        final = last ∧ steps ≤ bound ∧ returned value finish) entry cursor := by
  apply ArenaMeasured.of_totalWP_post total
  apply measured.mono_post
  rintro _ _ _ _ ⟨value, rfl, rfl, le⟩ result
  exact ⟨value, rfl, rfl, le, result⟩

end Ram.LanguageCompiler.ArenaReturns

namespace Ram.LanguageCompiler.HeapRep

open Complexity.Language

/-- A successful read of a represented cell fits as a source local. -/
theorem read_fits {w limit : Nat} {placement : Nat → Word w}
    {heap : Complexity.Language.Heap} {target : Source.State w}
    (rep : HeapRep placement limit heap target)
    {kind : CellTy} {buffer : Buffer kind} {index : Nat} {value : CellValue kind}
    (loaded : heap.read buffer index = .ok value) :
    ValueFits w (kind.toValue value) := by
  have bounded := (rep.read loaded).2.2
  cases kind <;> exact bounded

end Ram.LanguageCompiler.HeapRep

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w heapLimit depth : Nat} {Γ : List Ty} {result : Ty}
variable {normal : Complexity.Language.State Γ → Prop}
variable {returned : Value result → Complexity.Language.State Γ → Prop}
variable {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
variable {entry : Complexity.Language.State Γ} {cursor : Nat}
variable {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}

/-- A preloaded heap supplies the cell range. Retain the valid index as
an argument range when the continuation reuses it in a call. -/
theorem read_of_total_in_heap
    {limit : Nat} {placement : Nat → Word w} {target : Source.State w}
    {continuation : Complexity.Language.Stmt signatures (kind.toTy :: Γ) result}
    (total : TotalWP program (.read buffer index continuation) normal returned entry)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (memory : HeapRep placement limit entry.heap target)
    (body : ∀ value,
      entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value →
      ValueFits w (kind.toValue value) → index.eval entry.locals < 2 ^ w →
      TotalWP program continuation (fun finish => normal finish.tail)
        (fun result finish => returned result finish.tail)
        (Complexity.Language.State.cons (kind.toValue value) entry) →
      ArenaMeasured program w heapLimit depth continuation
        (fun finish control finalCursor steps =>
          post finish.tail control finalCursor (readCodeSize + steps))
        (Complexity.Language.State.cons (kind.toValue value) entry) cursor) :
    ArenaMeasured program w heapLimit depth (.read buffer index continuation) post entry cursor := by
  apply read_of_total total bufferFits (fun _ read => memory.read_fits read)
  intro value loaded small next
  obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp loaded
  exact body value loaded small (Nat.lt_trans bound bufferFits) next

end Ram.LanguageCompiler.ArenaMeasured

namespace Ram.LanguageCompiler.Arena.Tactic

open Lean Meta Elab Tactic
open Ram.LanguageCompiler.Tactic

/-- Carry a source theorem through supported decisions and heap operations.
Retain the specialized theorem under the chosen name at a stopping point. -/
syntax "ram_source_arena_walk" " using " term " as " ident : tactic

private def currentType : TacticM Lean.Expr := withMainContext do
  return (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData

private def rangeOrOutcome : TacticM Unit := withMainContext do
  -- The caller's open price can be exposed by apply. A local Nat
  -- with an unrelated role is not a proof of a resource obligation.
  unless ← isProp (← currentType) do return
  evalTactic (← `(tactic| first | assumption | ram_source_arena_step))

/-- Introduce equations from the checked rule. Stop at the source proof
of the child, before introducing anything in the child's own postcondition. -/
private partial def followTotal (name : TSyntax `ident) : TacticM Unit := withMainContext do
  let target ← currentType
  if target.isForall then
    if target.bindingDomain!.consumeMData.isAppOf ``Complexity.Language.TotalWP then
      let (fvar, goal) ← (← getMainGoal).intro1P
      replaceMainGoal [goal]
      withMainContext do
        let next ← Term.exprToSyntax (mkFVar fvar)
        let body ← currentType
        if body.isAppOf ``And then
          evalTactic (← `(tactic| apply And.intro))
        onGoals do
          if (← currentType).isAppOf ``Ram.LanguageCompiler.ArenaMeasured then
            evalTactic (← `(tactic| ram_source_arena_walk using $next as $name:ident))
          else
            rangeOrOutcome
    else
      evalTactic (← `(tactic| try assumption))
      unless (← getUnsolvedGoals).isEmpty do
        evalTactic (← `(tactic| intro))
        followTotal name
  else
    rangeOrOutcome

private def startsWithWrite (statement : Lean.Expr) : MetaM Bool := do
  let_expr Complexity.Language.Stmt.seq _ _ _ head _ := statement | return false
  return (← whnf head).isAppOf ``Complexity.Language.Stmt.write

/-- Match only local representations, without instantiating the caller's goals. -/
private def readEvidence? (width entry : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let heap ← mkAppM ``Complexity.Language.State.heap #[entry]
  for decl in ← getLCtx do
    let_expr Ram.LanguageCompiler.HeapRep w _ _ h _ := decl.type.consumeMData | continue
    if ← withNewMCtxDepth (do isDefEq w width <&&> isDefEq h heap) then
      return some decl.toExpr
  return none

elab_rules : tactic
  | `(tactic| ram_source_arena_walk using $evidence as $name:ident) => focus <| withMainContext do
    if (← currentType).isAppOf ``Ram.LanguageCompiler.ArenaReturns then
      evalTactic (← `(tactic| unfold Ram.LanguageCompiler.ArenaReturns))
    let_expr Ram.LanguageCompiler.ArenaMeasured _ p w _ _ _ _ _ _ s _ := ← measuredTarget |
      throwError "expected ArenaMeasured, ArenaObservation or ArenaReturns"
    let statement ← exposeStatement 7
    let program ← Term.exprToSyntax p
    let fragment ← Term.exprToSyntax statement
    let entry ← Term.exprToSyntax s
    let total ← Term.exprToSyntax (← Term.elabTermAndSynthesize (← `(term|
      ($evidence : Complexity.Language.TotalWP $program $fragment _ _ $entry))) none)
    let primitive := statement.isAppOf ``Complexity.Language.Stmt.letPrim
    if primitive || statement.isAppOf ``Complexity.Language.Stmt.alloc then
      let child ← if primitive then do
        evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.letPrim))
        `(term| (Complexity.Language.TotalWP.letPrim_iff _ _).mp $total)
      else do
        evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.alloc))
        `(term| (Complexity.Language.TotalWP.alloc_iff _ _ _).mp $total)
      onGoals do
        if let .letE _ _ value body _ := ← currentType then
          liftMetaTactic1 fun goal => goal.replaceTargetDefEq (body.instantiate1 value)
        if (← currentType).isAppOf ``Ram.LanguageCompiler.ArenaMeasured then
          evalTactic (← `(tactic| ram_source_arena_walk using $child as $name:ident))
        else
          rangeOrOutcome
      return
    if statement.isAppOf ``Complexity.Language.Stmt.read then
      if let some proof ← readEvidence? w s then
        let rep ← Term.exprToSyntax proof
        evalTactic (← `(tactic| refine Ram.LanguageCompiler.ArenaMeasured.read_of_total_in_heap
          $total ?_ $rep ?_))
      else
        evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.read_of_total $total))
    else if ← startsWithWrite statement then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.write_then_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.write then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.write_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.ite then
      evalTactic (← `(tactic| first
        | refine Ram.LanguageCompiler.ArenaMeasured.iteTrue_of_total $total
            (by first | rfl | assumption) ?_
        | refine Ram.LanguageCompiler.ArenaMeasured.iteFalse_of_total $total
            (by first | rfl | assumption) ?_
        | apply Ram.LanguageCompiler.ArenaMeasured.ite_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.matchOption then
      evalTactic (← `(tactic|
        apply Ram.LanguageCompiler.ArenaMeasured.matchOption_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.scope then
      evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.scope_of_total $total))
    else if statement.isAppOf ``Complexity.Language.Stmt.skip ||
        statement.isAppOf ``Complexity.Language.Stmt.ret then
      if statement.isAppOf ``Complexity.Language.Stmt.ret then
        evalTactic (← `(tactic| have $name := (Complexity.Language.TotalWP.ret_iff _).mp $total))
      else
        evalTactic (← `(tactic| have $name := Complexity.Language.TotalWP.skip_iff.mp $total))
      rangeOrOutcome
      return
    else
      evalTactic (← `(tactic| have $name := $total))
      return
    onGoals (followTotal name)

end Ram.LanguageCompiler.Arena.Tactic
