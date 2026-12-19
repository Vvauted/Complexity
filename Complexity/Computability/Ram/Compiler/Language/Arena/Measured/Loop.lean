/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Loop.Models
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Bound
import Complexity.Computability.Ram.Compiler.Language.CostBound.Locals

/-!
# Composing measured loop rounds

Existing guard and body measurements compose through the mathematical loop
rule without client-side coordinate transport or execution-witness unpacking.
Their postconditions establish the resource invariant using the source
contract's observation at the actual final heap. The representation need not
determine a runtime handle, and guards need not leave the heap or cursor fixed.

`ArenaReady.while_model_of_measured` uses a supplied finite loop execution for
termination and only establishes readiness. For direct structural proofs,
`ArenaMeasured.while_wellFounded` composes measured rounds with a mathematical
descent argument and a separate potential. `ArenaMeasured.while_count` handles
unit increments and uniform fragment bounds in ordinary local coordinates.
All counts come from the same execution's `ArenaExecutionCost` constructors.
-/

namespace Ram.LanguageCompiler.ArenaReady

open Complexity.Language

universe u

/-- Compose existing measured rounds with their mathematical source contracts.
The source observations feed resource preservation at each actual final heap
and cursor. The body contract excludes early returns; the guard preserves the
mathematical model, but neither fragment is required to preserve the heap. -/
theorem while_model_of_measured {Model : Type u}
    {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {Γ : List Ty} {result : Ty} {Locals : Type}
    {w heapLimit depth cursor : Nat}
    {guard : Complexity.Language.Stmt signatures Γ .bool}
    {body : Complexity.Language.Stmt signatures Γ result}
    (view : Env Γ ≃ Locals)
    (stateRel : Model → Locals → Heap → Prop) (test : Model → Bool) (next : Model → Model)
    (guardSpec : ∀ model,
      Stmt.BlockSpec (fun locals => Stmt.observe view guard program locals) (stateRel model)
        (fun _ _ _ _ => False)
        (fun _ _ again output finish => again = test model ∧ stateRel model output finish))
    (bodySpec : ∀ model, test model = true →
      Stmt.BlockSpec (fun locals => Stmt.observe view body program locals) (stateRel model)
        (fun _ _ output finish => stateRel (next model) output finish)
        (fun _ _ _ _ _ => False))
    (invariant : Model → Heap → Nat → Prop)
    (guardMeasured : ∀ model locals heap start, invariant model heap start →
      stateRel model locals heap →
      ArenaMeasured program w heapLimit depth guard
        (fun after _ finalCursor _ =>
          stateRel model (view after.locals) after.heap → invariant model after.heap finalCursor)
        ⟨view.symm locals, heap⟩ start)
    (bodyMeasured : ∀ model locals heap start, invariant model heap start →
      test model = true → stateRel model locals heap →
      ArenaMeasured program w heapLimit depth body
        (fun after _ finalCursor _ => stateRel (next model) (view after.locals) after.heap →
          invariant (next model) after.heap finalCursor)
        ⟨view.symm locals, heap⟩ start)
    {model : Model} {entry finish : Complexity.Language.State Γ} {control : Control result}
    (execution : Complexity.Language.Exec program (.while guard body) entry finish control)
    (represented : stateRel model (view entry.locals) entry.heap)
    (initial : invariant model entry.heap cursor)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish) :
    ∃ finalCursor, ArenaReady execution w heapLimit depth cursor finalCursor ∧
      control = .normal ∧ ∃ finalModel,
        stateRel finalModel (view finish.locals) finish.heap ∧
        invariant finalModel finish.heap finalCursor ∧ test finalModel = false := by
  apply while_model_of_exec view stateRel test next guardSpec bodySpec invariant
    (execution := execution) (represented := represented) (initial := initial)
    (successful := successful)
  · intro model current start valid related after decision tested observed
    have measured := guardMeasured model (view current.locals) current.heap start valid related
    simp only [Equiv.symm_apply_apply] at measured
    obtain ⟨finalCursor, _, ready, _, preserved⟩ :=
      measured.at_exec tested
    exact ⟨finalCursor, ready, preserved observed⟩
  · intro model current start valid active related after iterated observed
    have measured := bodyMeasured model (view current.locals) current.heap start valid active related
    simp only [Equiv.symm_apply_apply] at measured
    obtain ⟨finalCursor, _, ready, _, preserved⟩ :=
      measured.at_exec iterated
    exact ⟨finalCursor, ready, preserved observed⟩

end Ram.LanguageCompiler.ArenaReady

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

universe u

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w heapLimit depth : Nat} {Γ : List Ty} {result : Ty}
variable {guard : Complexity.Language.Stmt signatures Γ .bool}
variable {body : Complexity.Language.Stmt signatures Γ result}
variable {entry : Complexity.Language.State Γ} {cursor : Nat}

/-- Measure a loop by composing actual rounds. The index can carry ghost data
such as a processed prefix. A continuing round supplies a smaller index and
pays for both fragments, loop control and the remaining potential. A false
guard or a direct return pays only for the path taken. Both may change the heap
and cursor, and neither needs a successor index. -/
theorem while_wellFounded {Index : Type u} {relation : Index → Index → Prop}
    (wf : WellFounded relation)
    (invariant : Index → Complexity.Language.State Γ → Nat → Prop)
    (potential : Index → Nat)
    (post : Complexity.Language.State Γ → Control result → Nat → Prop)
    (step : ∀ index current start, invariant index current start →
      ArenaMeasured program w heapLimit depth guard
        (fun afterGuard decision guardCursor guardSteps =>
          ∃ again : Bool, decision = .returned again ∧
            if again then
              ArenaMeasured program w heapLimit depth body
                (fun afterBody outcome bodyCursor bodySteps => match outcome with
                  | .normal => ∃ next, invariant next afterBody bodyCursor ∧ relation next index ∧
                      guardSteps + bodySteps + potential next + 10 ≤ potential index
                  | .returned value => post afterBody (.returned value) bodyCursor ∧
                      guardSteps + bodySteps + 17 ≤ potential index
                  | .fault _ => False)
                afterGuard guardCursor
            else post afterGuard .normal guardCursor ∧ guardSteps + 11 ≤ potential index)
        current start)
    {index : Index} (initial : invariant index entry cursor) :
    ArenaMeasured program w heapLimit depth (.while guard body)
      (fun finish control finalCursor steps =>
        post finish control finalCursor ∧ steps ≤ potential index) entry cursor := by
  induction index using wf.induction generalizing entry cursor with
  | h index ih =>
    obtain ⟨afterGuard, _, guardCursor, guardSteps, tested, guardReady, guardCost,
      again, rfl, branch⟩ := step index entry cursor initial
    cases again with
    | false =>
      exact ⟨afterGuard, .normal, guardCursor, _, .whileFalse tested,
        .whileFalse guardReady, .whileFalse guardCost, branch⟩
    | true =>
      obtain ⟨afterBody, outcome, bodyCursor, bodySteps, iterated, bodyReady,
        bodyCost, completed⟩ := branch
      cases outcome with
      | normal =>
        obtain ⟨next, preserved, smaller, paid⟩ := completed
        obtain ⟨finish, control, finalCursor, steps, rest, ready, cost, observed, bounded⟩ :=
          ih next smaller preserved
        exact ⟨finish, control, finalCursor, _, .whileTrue tested iterated rest,
          .whileTrue guardReady bodyReady ready, .whileTrue guardCost bodyCost cost,
          observed, by omega⟩
      | returned value =>
        exact ⟨afterBody, .returned value, bodyCursor, _, .whileReturn tested iterated,
          .whileReturn guardReady bodyReady, .whileReturn guardCost bodyCost, completed⟩
      | fault _ => exact False.elim completed

/-- Measure a loop from `index` up to `stop` in the loop's local view. The
invariant relates the mathematical index to actual locals, heap and cursor.
Testing preserves that relation at the same index. The whole body, including
any cursor increment in the source, completes normally and advances it by one.
The result includes the invariant after the final false guard, even for an
empty traversal. Uniform bounds may be supplied with `with_bound`. -/
theorem while_count {Locals : Type} (view : Env Γ ≃ Locals) (stop : Nat)
    (invariant : Nat → Locals → Heap → Nat → Prop)
    (guardBound bodyBound : Nat)
    (guardMeasured : ∀ i locals heap start, i ≤ stop → invariant i locals heap start →
      ArenaMeasured program w heapLimit depth guard
        (fun after control finalCursor steps =>
          (control = .returned (decide (i < stop)) ∧
            invariant i (view after.locals) after.heap finalCursor) ∧ steps ≤ guardBound)
        ⟨view.symm locals, heap⟩ start)
    (bodyMeasured : ∀ i locals heap start, i < stop → invariant i locals heap start →
      ArenaMeasured program w heapLimit depth body
        (fun after control finalCursor steps =>
          (control = .normal ∧ invariant (i + 1) (view after.locals) after.heap finalCursor) ∧
            steps ≤ bodyBound)
        ⟨view.symm locals, heap⟩ start)
    {index : Nat} (inside : index ≤ stop)
    (initial : invariant index (view entry.locals) entry.heap cursor) :
    ArenaMeasured program w heapLimit depth (.while guard body)
      (fun finish control finalCursor steps =>
        (control = .normal ∧ invariant stop (view finish.locals) finish.heap finalCursor) ∧
          steps ≤ StmtCostBound.whileLinearBound guardBound bodyBound (stop - index))
      entry cursor := by
  let remaining := fun i => stop - i
  refine while_wellFounded (measure remaining).wf
    (fun i state start => i ≤ stop ∧ invariant i (view state.locals) state.heap start)
    (fun i => StmtCostBound.whileLinearBound guardBound bodyBound (remaining i))
    (fun state control start =>
      control = .normal ∧ invariant stop (view state.locals) state.heap start)
    ?_ (index := index) ⟨inside, initial⟩
  rintro i current start ⟨within, valid⟩
  have test := guardMeasured i (view current.locals) current.heap start within valid
  simp only [Equiv.symm_apply_apply] at test
  refine test.mono_post ?_
  rintro afterGuard decision guardCursor guardSteps ⟨⟨tested, guarded⟩, guardCost⟩
  refine ⟨decide (i < stop), tested, ?_⟩
  split
  · rename_i active
    have lt := of_decide_eq_true active
    have iteration := bodyMeasured i (view afterGuard.locals) afterGuard.heap guardCursor lt guarded
    simp only [Equiv.symm_apply_apply] at iteration
    refine iteration.mono_post ?_
    rintro afterBody _ bodyCursor bodySteps ⟨⟨rfl, advanced⟩, bodyCost⟩
    have decreases : remaining (i + 1) < remaining i := by unfold remaining; omega
    refine ⟨i + 1, ⟨lt, advanced⟩, decreases, ?_⟩
    exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add guardCost bodyCost) _) 10).trans
        (StmtCostBound.whileLinearBound_step guardBound bodyBound decreases)
  · rename_i stopped
    have same : i = stop := Nat.le_antisymm within (by simpa using stopped)
    subst i
    exact ⟨⟨rfl, guarded⟩, le_trans (Nat.add_le_add_right guardCost 11)
      (StmtCostBound.whileLinearBound_exit _ _ _)⟩

end Ram.LanguageCompiler.ArenaMeasured
