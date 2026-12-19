/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Loop

/-!
# Measuring a source loop with a natural rank

`RankedLoop.measured` reuses the source certificate's progress and both
exit postconditions. Each fragment must preserve the arena cursor. Its
locals and heap can change, including during the last guard.
-/

namespace Complexity.Language

open Ram.LanguageCompiler

universe u

/-- Pay for at most `n` continuations and one final false guard or direct
return. A body can still return at rank zero. -/
def RankedLoop.bound (g b n : Nat) : Nat := (g + b + 10) * n + (g + b + 17)

/-- Attach uniform fragment costs and readiness to the executions supplied
by a ranked source loop. The body starts at the true guard's actual final
state. Only a normal body needs the source certificate's strict decrease. -/
theorem RankedLoop.measured {signatures : List Signature} {Γ : List Ty} {result : Ty}
    {program : Program signatures} {guard : Stmt signatures Γ .bool}
    {body : Stmt signatures Γ result} {Index : Type u}
    {w heapLimit depth cursor : Nat}
    (proof : RankedLoop program guard body Index)
    (guardPrice : FragmentCost program guard) (bodyPrice : FragmentCost program body)
    {i : Index} {entry : State Γ}
    (initial : proof.invariant i entry)
    (readyGuard : ∀ j s, proof.invariant j s → ∀ after again
      (tested : Exec program guard s after (.returned again)),
        ArenaReady tested w heapLimit depth cursor cursor)
    (readyBody : ∀ j s, proof.active j s → ∀ after ctrl
      (acted : Exec program body s after ctrl),
        ctrl.Satisfies (fun _ => True) (fun _ _ => True) after →
        ArenaReady acted w heapLimit depth cursor cursor) :
    ArenaMeasured program w heapLimit depth (.while guard body)
      (fun finish ctrl last steps =>
        (ctrl.Satisfies proof.normal proof.returned finish ∧ last = cursor) ∧
        steps ≤ RankedLoop.bound guardPrice.val bodyPrice.val (proof.rank i)) entry cursor := by
  refine ArenaMeasured.while_wellFounded (measure proof.rank).wf
    (fun j s start => proof.invariant j s ∧ start = cursor)
    (fun j => RankedLoop.bound guardPrice.val bodyPrice.val (proof.rank j))
    (fun finish ctrl last => ctrl.Satisfies proof.normal proof.returned finish ∧ last = cursor)
    ?_ (index := i) ⟨initial, rfl⟩
  rintro j s start ⟨valid, rfl⟩
  obtain ⟨after, decision, tested, observed⟩ := proof.test j s valid
  cases decision with
  | normal | fault _ => exact False.elim observed
  | returned again =>
    have testReady := readyGuard j s valid after again tested
    obtain ⟨guardSteps, testCost⟩ := testReady.exists_cost
    have guardLe := guardPrice.property w heapLimit depth s tested testReady testCost
    refine ⟨after, _, _, guardSteps, tested, testReady, testCost, again, rfl, ?_⟩
    cases again with
    | false =>
      refine ⟨⟨observed, rfl⟩, ?_⟩
      dsimp only [RankedLoop.bound]
      omega
    | true =>
      obtain ⟨finish, ctrl, acted, outcome⟩ := proof.advance j after observed
      have success : ctrl.Satisfies (fun _ => True) (fun _ _ => True) finish := by
        cases ctrl with
        | normal | returned _ => trivial
        | fault _ => exact outcome
      have bodyReady := readyBody j after observed finish ctrl acted success
      obtain ⟨bodySteps, bodyCost⟩ := bodyReady.exists_cost
      have bodyLe := bodyPrice.property w heapLimit depth after acted bodyReady bodyCost
      refine ⟨finish, ctrl, _, bodySteps, acted, bodyReady, bodyCost, ?_⟩
      cases ctrl with
      | fault _ => exact outcome
      | returned _ =>
        refine ⟨⟨outcome, rfl⟩, ?_⟩
        dsimp only [RankedLoop.bound]
        omega
      | normal =>
        obtain ⟨next, preserved, smaller⟩ := outcome
        refine ⟨next, ⟨preserved, rfl⟩, smaller, ?_⟩
        have paid := StmtCostBound.whileLinearBound_step guardPrice.val bodyPrice.val smaller
        unfold StmtCostBound.whileLinearBound at paid
        dsimp only [RankedLoop.bound]
        omega

end Complexity.Language
