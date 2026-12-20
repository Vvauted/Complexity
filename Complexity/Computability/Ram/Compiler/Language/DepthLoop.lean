/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.DepthBound

/-!
# Uniform call depth for loops

Each guard and body reuse the same capacity across all realized rounds.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A loop needs the larger of the uniform guard and body capacities.
The body starts at the actual state left by the guard. A direct return
preserves its result and heap without requiring another test. -/
theorem StmtDepthBound.while_uniform
    {signatures : List Signature} {Γ : List Ty} {result : Ty}
    {program : Complexity.Language.Program signatures}
    {guard : Complexity.Language.Stmt signatures Γ .bool}
    {body : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {guardDepth bodyDepth : Nat}
    (tests : ∀ state, StmtDepthBound program guard state guardDepth)
    (iterations : ∀ state, StmtDepthBound program body state bodyDepth) :
    StmtDepthBound program (.while guard body) entry (max guardDepth bodyDepth) := by
  intro w depth finish control execution
  generalize same : Complexity.Language.Stmt.while guard body = stmt at execution ⊢
  revert guard body
  induction execution <;> intro guard body tests iterations same <;> cases same
  case whileFalse test _ =>
    exact .whileFalse ((tests _ test).mono_depth (Nat.le_max_left _ _))
  case whileTrue test iteration _ _ _ ihRest =>
    exact .whileTrue ((tests _ test).mono_depth (Nat.le_max_left _ _))
      ((iterations _ iteration).mono_depth (Nat.le_max_right _ _))
      (ihRest tests iterations rfl)
  case whileReturn test iteration _ _ =>
    exact .whileReturn ((tests _ test).mono_depth (Nat.le_max_left _ _))
      ((iterations _ iteration).mono_depth (Nat.le_max_right _ _))

end Ram.LanguageCompiler
