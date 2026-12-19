/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# Sequential scratch space

Two initializations pay for every cell but reuse the same arena mark.
The threshold below characterizes statement readiness and measurement,
independently of the placement and width obligations for a machine launch.
-/

namespace Complexity.Language.Examples.ScratchPeak

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
  {Γ : List Ty} {entry : State Γ} {w limit depth cursor n m : Nat}

/-- Initialize a temporary buffer and drop its only handle before release. -/
def scratch (n : Nat) : Stmt signatures Γ .nat :=
  .scope (.alloc (kind := .nat) (.nat n) (.nat 0) .skip)

/-- Each reservation has its own lifetime. -/
def pair (n m : Nat) : Stmt signatures Γ .nat :=
  .seq (scratch n) (scratch m)

/-- The outer locals survive and trimming removes exactly the new object. -/
theorem scratch_total (rooted : entry.locals.Rooted entry.heap) :
    TotalWP program (scratch n) (fun s => s = entry) (fun _ _ => False) entry := by
  apply TotalWP.scope
  apply (TotalWP.alloc_iff _ _ _).mpr
  refine TotalWP.skip_iff.mpr ⟨⟨rooted, trivial⟩, ?_⟩
  exact congrArg (fun heap => State.mk entry.locals heap)
    (Heap.take_alloc_self (τ := .nat) _ n 0)

/-- Both scopes finish normally and restore the whole entry state without a budget. -/
theorem pair_total (rooted : entry.locals.Rooted entry.heap) :
    TotalWP program (pair n m) (fun s => s = entry) (fun _ _ => False) entry := by
  apply (TotalWP.seq_iff _ _).mpr
  apply (scratch_total rooted).mono_post
  · rintro _ rfl
    exact scratch_total rooted
  · exact fun _ _ h => h

/-- Exact cost and cursor of one reservation, including its scope instructions. -/
theorem scratch_measured (rooted : entry.locals.Rooted entry.heap)
    (capacity : cursor + n ≤ limit) :
    ArenaMeasured program w limit depth (scratch n)
      (fun s control last steps => s = entry ∧ control = .normal ∧
        last = cursor ∧ steps = 14 * n + 24) entry cursor := by
  have total := scratch_total (n := n) (program := program) rooted
  ram_source_arena_walk using total as exitFact

/-- Normal sequencing adds two instructions. Both initializations run. -/
theorem pair_measured (rooted : entry.locals.Rooted entry.heap)
    (capacity : cursor + max n m ≤ limit) :
    ArenaMeasured program w limit depth (pair n m)
      (fun s control last steps => s = entry ∧ control = .normal ∧
        last = cursor ∧ steps = 14 * (n + m) + 50) entry cursor := by
  have left : cursor + n ≤ limit := by omega
  have right : cursor + m ≤ limit := by omega
  apply ArenaMeasured.seq
  apply (scratch_measured rooted left).mono_post
  rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  apply (scratch_measured rooted right).mono_post
  rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, by omega⟩

/-- Even an unrestricted postcondition cannot hide either capacity check. -/
theorem pair_capacity {post : State Γ → Control .nat → Nat → Nat → Prop}
    (measured : ArenaMeasured program w limit depth (pair n m) post entry cursor) :
    cursor + max n m ≤ limit := by
  obtain ⟨_, _, _, _, _, ready, _⟩ := measured
  cases ready with
  | seqNormal first second =>
    cases first with
    | scope body =>
      cases body with
      | alloc _ left _ =>
        cases second with
        | scope rest =>
          cases rest with
          | alloc _ right _ =>
            change cursor + n ≤ limit at left
            change cursor + m ≤ limit at right
            omega
  | seqReturn first =>
    cases first with
    | scope body =>
      cases body with
      | alloc _ _ tail => cases tail

example (rooted : entry.locals.Rooted entry.heap) :
    ArenaMeasured program w (cursor + 5) depth (pair 3 5)
      (fun _ _ _ steps => steps = 162) entry cursor ∧ cursor + 5 < cursor + (3 + 5) := by
  refine ⟨?_, by omega⟩
  apply (pair_measured (n := 3) (m := 5) rooted (Nat.le_refl _)).mono_post
  exact fun _ _ _ _ h => h.2.2.2

example : ¬ ArenaMeasured program w (cursor + 4) depth (pair 3 5)
    (fun _ _ _ _ => True) entry cursor := by
  intro measured
  have := pair_capacity measured
  omega

end Complexity.Language.Examples.ScratchPeak
