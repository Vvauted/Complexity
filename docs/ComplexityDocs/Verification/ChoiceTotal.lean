/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ChoiceTotal

/-!
# Carrying source proofs through decisions

Use `ArenaMeasured.ite_of_total` when the guard is symbolic. Here the true
path returns a word and the false path continues. The selection equations
determine the exact instruction count. The source proof supplies the
appropriate postcondition on each path, independently of the word width.
-/

namespace ComplexityDocs.Verification.ChoiceTotal

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Γ : List Ty} {entry : Complexity.Language.State Γ} {w limit depth cursor : Nat}
variable {normal : Complexity.Language.State Γ → Prop}
variable {returned : Value .nat → Complexity.Language.State Γ → Prop}

example {guard : Atom Γ .bool} {answer : Atom Γ .nat}
    (total : TotalWP program (.ite guard (.ret answer) .skip) normal returned entry)
    (fits : guard.eval entry.locals = true → answer.eval entry.locals < 2 ^ w) :
    ArenaMeasured program w limit depth (.ite guard (.ret answer) .skip)
      (fun finish control next steps =>
        control.Satisfies normal returned finish ∧ next = cursor ∧
          steps = if guard.eval entry.locals then 7 else 2) entry cursor := by
  apply ArenaMeasured.ite_of_total total
  · intro selected branch
    apply ArenaMeasured.ret
    · exact fits selected
    rw [if_pos selected]
    exact ⟨(TotalWP.ret_iff answer).mp branch, rfl, rfl⟩
  · intro selected branch
    apply ArenaMeasured.skip
    rw [selected]
    exact ⟨TotalWP.skip_iff.mp branch, rfl, rfl⟩

/-!
With a known false guard, the other statement can be arbitrary. No proof
about its readiness or cost is required.
-/

example {guard : Atom Γ .bool} {other : Complexity.Language.Stmt signatures Γ .nat}
    (total : TotalWP program (.ite guard other .skip) normal returned entry)
    (selected : guard.eval entry.locals = false) :
    ArenaMeasured program w limit depth (.ite guard other .skip)
      (fun finish _ _ steps => normal finish ∧ steps = 2) entry cursor := by
  apply ArenaMeasured.iteFalse_of_total total selected
  intro branch
  exact ArenaMeasured.skip ⟨TotalWP.skip_iff.mp branch, rfl⟩

/-!
Even an empty `some` arm copies its payload. The tag equation selects the
range fact for that payload. The branch's source proof already projects
the temporary local away on exit.
-/

example {value : Atom Γ (.option .nat)}
    (total : TotalWP program (.matchOption value .skip .skip) normal returned entry)
    (fits : ∀ n, value.eval entry.locals = some n → n < 2 ^ w) :
    ArenaMeasured program w limit depth (result := .nat) (.matchOption value .skip .skip)
      (fun finish _ next steps => normal finish ∧ next = cursor ∧
        steps = if (value.eval entry.locals).isSome then 5 else 2) entry cursor := by
  apply ArenaMeasured.matchOption_of_total total
  · intro selected branch
    apply ArenaMeasured.skip
    rw [selected]
    exact ⟨TotalWP.skip_iff.mp branch, rfl, rfl⟩
  · intro payload selected branch
    constructor
    · fail_if_success solve | clear fits; simp [ValueFits]
      exact fits payload selected
    · apply ArenaMeasured.skip
      rw [selected]
      rw [TotalWP.skip_iff] at branch
      exact ⟨branch, rfl, rfl⟩

end ComplexityDocs.Verification.ChoiceTotal
