/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return

/-!
# Increasing the available call depth of a measured execution

Sequential calls may share a common depth bound. Increasing the available
nesting preserves the source execution, its arena cursors and its exact core
count. A physical launch still needs space for the chosen depth.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {Γ : List Ty} {result : Ty} {stmt : Complexity.Language.Stmt signatures Γ result}
  {entry finish : Complexity.Language.State Γ} {control : Control result}
  {execution : Complexity.Language.Exec program stmt entry finish control}
  {w limit depth depth' cursor last : Nat}

/-- Allow more nested calls on the same execution, retaining all range,
allocation and scope evidence and the exact entry and exit cursors. -/
theorem ArenaReady.mono_depth (smaller : ArenaReady execution w limit depth cursor last)
    (le : depth ≤ depth') : ArenaReady execution w limit depth' cursor last := by
  induction smaller generalizing depth' with
  | skip entry => exact .skip entry
  | assign target value entry fits => exact .assign target value entry fits
  | letPrim fits _ ih => exact .letPrim fits (ih le)
  | read bufferFits indexFits valueFits _ ih =>
      exact .read (loaded := by assumption) bufferFits indexFits valueFits (ih le)
  | readNode valueFits _ ih => exact .readNode (found := by assumption) valueFits (ih le)
  | write bufferFits indexFits valueFits =>
      exact .write (written := by assumption) bufferFits indexFits valueFits
  | slice bufferFits offsetFits lengthFits viewFits _ ih =>
      exact .slice (sliced := by assumption) bufferFits offsetFits lengthFits viewFits (ih le)
  | alloc initialFits capacity _ ih => exact .alloc initialFits capacity (ih le)
  | consNode headFits tailFits capacity _ ih => exact .consNode headFits tailFits capacity (ih le)
  | scope _ ih => exact .scope (safe := by assumption) (ih le)
  | seqNormal _ _ ihHead ihTail => exact .seqNormal (ihHead le) (ihTail le)
  | seqReturn _ ih => exact .seqReturn (ih le)
  | iteTrue _ ih => exact .iteTrue (test := by assumption) (ih le)
  | iteFalse _ ih => exact .iteFalse (test := by assumption) (ih le)
  | matchNone _ ih => exact .matchNone (selected := by assumption) (ih le)
  | matchSome fits _ ih => exact .matchSome (selected := by assumption) fits (ih le)
  | whileFalse _ ih => exact .whileFalse (ih le)
  | whileTrue _ _ _ ihGuard ihBody ihRest =>
      exact .whileTrue (ihGuard le) (ihBody le) (ihRest le)
  | whileReturn _ _ ihGuard ihBody => exact .whileReturn (ihGuard le) (ihBody le)
  | ret value entry fits => exact .ret value entry fits
  | callReturn arguments _ _ ihCallee ihBody =>
      cases depth' with
      | zero => exact False.elim (Nat.not_succ_le_zero _ le)
      | succ _ =>
          exact .callReturn arguments (ihCallee (Nat.le_of_succ_le_succ le)) (ihBody le)

/-- The core count is unchanged when readiness uses a larger depth. -/
theorem ArenaExecutionCost.mono_depth {ready : ArenaReady execution w limit depth cursor last}
    {steps : Nat} (cost : ArenaExecutionCost ready steps) (le : depth ≤ depth') :
    ArenaExecutionCost (ready.mono_depth le) steps := by
  obtain ⟨_, lifted⟩ := (ready.mono_depth le).exists_cost
  exact lifted.deterministic cost ▸ lifted

/-- Reuse the full measured postcondition, including observations of the
actual final heap, control, cursor and instruction count. -/
theorem ArenaMeasured.mono_depth
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    (smaller : ArenaMeasured program w limit depth stmt post entry cursor)
    (le : depth ≤ depth') : ArenaMeasured program w limit depth' stmt post entry cursor := by
  obtain ⟨finish, control, last, steps, run, ready, cost, observed⟩ := smaller
  exact ⟨finish, control, last, steps, run, ready.mono_depth le, cost.mono_depth le, observed⟩

/-- Use a returning block at a common caller depth with its original time
bound and exact final cursor. -/
theorem ArenaReturns.mono_depth {bound : Nat}
    (smaller : ArenaReturns program w limit depth stmt entry cursor last bound)
    (le : depth ≤ depth') : ArenaReturns program w limit depth' stmt entry cursor last bound :=
  ArenaMeasured.mono_depth smaller le

end Ram.LanguageCompiler
