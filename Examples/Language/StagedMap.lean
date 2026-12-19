import Examples.Language.MapProgram

/-!
# Two bounded increments on the same view

The second call observes the first call's writes. Only the mathematical
description of the result combines the two passes into one map.
-/

namespace Complexity.Language.Examples.Traversal

source_program Staged importing Implementation where
  def mapTwice (xs : Buffer Nat) (c : Nat) (d : Nat) : Buffer Nat := do
    Implementation.boundedMap xs c
    Implementation.boundedMap xs d
    return xs

/-- Update the preloaded array twice, returning the original view. -/
def stagedProgram : Complexity.Program (Array Nat × Nat × Nat) (Array Nat) :=
  program% Staged.mapTwice

/-- The first cap itself receives one more increment before the second cap applies. -/
theorem stagedProgram_correct :
    stagedProgram.Correct (fun _ => True)
      (fun x out => out = x.1.map (fun n => min (n + 2) (min (x.2.1 + 1) x.2.2))) := by
  intro x _
  have input := stagedProgram.input_represented x
  let xs := (stagedProgram.args x).head
  obtain ⟨middle, first, updated⟩ := boundedMap_eval xs x.2.1 input.1
  obtain ⟨finish, second, final⟩ := boundedMap_eval xs x.2.2 updated
  refine ⟨_, ⟨xs, finish, ?_, final⟩, ?_⟩
  · change Staged.mapTwice xs x.2.1 x.2.2 _ = _
    rw [Staged.mapTwice_eq]
    simp only [ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk,
      Bind.bind, Pure.pure, StateT.bind, StateT.pure, first, second, Part.bind_some]
  · rw [Array.map_map]
    congr 1
    funext n
    change min (min (n + 1) x.2.1 + 1) x.2.2 = min (n + 2) (min (x.2.1 + 1) x.2.2)
    rw [← min_assoc]
    by_cases h : n + 1 ≤ x.2.1
    · rw [min_eq_left h, min_eq_left (Nat.succ_le_succ h)]
    · have le := Nat.le_of_not_ge h
      rw [min_eq_right le, min_eq_right (Nat.succ_le_succ le)]

example (c d : Nat) : stagedProgram.Returns (#[], c, d) #[] := by
  obtain ⟨_, returned, rfl⟩ := stagedProgram_correct (#[], c, d) trivial
  simpa using returned

-- Reading the original array again at the second call would give #[1, 3, 5].
example : stagedProgram.Returns (#[0, 2, 9], 3, 5) #[2, 4, 4] ∧
    ¬ stagedProgram.Returns (#[0, 2, 9], 3, 5) #[1, 3, 5] := by
  obtain ⟨_, returned, result⟩ := stagedProgram_correct (#[0, 2, 9], 3, 5) trivial
  have result : _ = #[2, 4, 4] := result.trans (by
    apply Array.toList_inj.mp
    rw [Array.toList_map]
    rfl)
  have actual : stagedProgram.Returns (#[0, 2, 9], 3, 5) #[2, 4, 4] := result ▸ returned
  exact ⟨actual, fun stale => (by decide : #[2, 4, 4] ≠ #[1, 3, 5]) (actual.unique stale)⟩

end Complexity.Language.Examples.Traversal
