/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-!
# Measured returns for an observed Boolean branch

A guard equation selects the child at the current entry. Its return
and exit cursor are preserved, and the compiler adds the jump cost
for that direction.
-/

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {Γ : List Ty} {result : Ty} {entry : Complexity.Language.State Γ}
  {w limit depth cursor last bound : Nat}
  {condition : Atom Γ .bool} {yes no : Complexity.Language.Stmt signatures Γ result}

/-- A true guard adds three instructions to the selected return. -/
theorem branch_true (chosen : condition.eval entry.locals = true)
    (body : ArenaReturns program w limit depth yes entry cursor last bound) :
    ArenaReturns program w limit depth (.ite condition yes no) entry cursor last (bound + 3) := by
  refine ArenaMeasured.iteTrue chosen (body.mono_post ?_)
  rintro _ _ _ _ ⟨value, returned, exitEq, le⟩
  exact ⟨value, returned, exitEq, Nat.add_le_add_right le _⟩

/-- A false guard adds two instructions to the selected return. -/
theorem branch_false (chosen : condition.eval entry.locals = false)
    (body : ArenaReturns program w limit depth no entry cursor last bound) :
    ArenaReturns program w limit depth (.ite condition yes no) entry cursor last (bound + 2) := by
  refine ArenaMeasured.iteFalse chosen (body.mono_post ?_)
  rintro _ _ _ _ ⟨value, returned, exitEq, le⟩
  exact ⟨value, returned, exitEq, Nat.add_le_add_right le _⟩

end Ram.LanguageCompiler.ArenaReturns
