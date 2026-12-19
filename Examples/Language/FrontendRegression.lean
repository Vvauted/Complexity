/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Std.Tactic.Do

/-!
# A while guard below a newer mutable binding

The loop reads its older counter in the guard and updates both locals in the
body. The generated mathematical guard and step suffice to prove the result
of the original source action for every input and initial heap.
-/

namespace Complexity.Language.Examples.FrontendRegression

open scoped Std.Do Part.TotalCorrectness

source_program Counter where
  def tally (n : Nat) : Nat := do
    let mut remaining := n
    let mut total := 0
    while 0 < remaining do
      total := total + 1
      remaining := remaining - 1
    return total

open Counter.tally_loop1 in
/-- Each iteration moves one unit from the remaining count to the result. -/
theorem tally_correct :
    Counter.tally_contract (fun _ _ => True) (fun n _ result _ => result = n) := by
  apply (Counter.tally_contract_iff_triple _ _).mpr
  intro n heap
  let invariant : Model → Prop := fun s => model_total s + model_remaining s = n
  have positive (s : Model) (active : modelGuard s = true) : 0 < model_remaining s :=
    of_decide_eq_true active
  have preserved : ∀ s, invariant s → modelGuard s = true → invariant (modelStep s) := by
    intro s valid active
    have := positive s active
    change model_total s + model_remaining s = n at valid
    change model_total s + 1 + (model_remaining s - 1) = n
    omega
  have decreases : ∀ s, invariant s → modelGuard s = true →
      model_remaining (modelStep s) < model_remaining s := by
    intro s _ active
    have := positive s active
    change model_remaining s - 1 < model_remaining s
    omega
  have loopSpec := model_spec invariant (measure model_remaining).wf preserved decreases
    (mkModel (remaining := n) (total := 0) (n := n)) (Nat.zero_add n)
  rw [Counter.tally_eq]
  mvcgen [loopSpec]
  refine ⟨rfl, ?_⟩
  intro finalModel output finish represented valid stopped
  have empty : model_remaining finalModel = 0 :=
    Nat.eq_zero_of_not_pos (of_decide_eq_false stopped)
  have result : model_total finalModel = n := by
    simpa only [invariant, empty, Nat.add_zero] using valid
  mvcgen
  exact (Eq.symm (model_rel_total represented)).trans result

end Complexity.Language.Examples.FrontendRegression
