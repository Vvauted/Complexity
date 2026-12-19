import Examples.Language.Traversal
import Complexity.Program.Syntax

/-!
# Returning the buffer updated by an imported traversal

The caller returns the original view. Its array result is observed at the
heap left by the call, including when the traversal performs no writes.
-/

namespace Complexity.Language.Examples.Traversal

source_program Mapped importing Implementation where
  def applyMap (xs : Buffer Nat) (limit : Nat) : Buffer Nat := do
    Implementation.boundedMap xs limit
    return xs

/-- Run the in-place traversal on a preloaded array and return its contents. -/
def mapProgram : Complexity.Program (Array Nat × Nat) (Array Nat) := program% Mapped.applyMap

/-- Both the successful call and the returned array use the same final heap. -/
theorem mapProgram_correct :
    mapProgram.Correct (fun _ => True) (fun x out => out = x.1.map (fun n => min (n + 1) x.2)) := by
  intro x _
  have input := mapProgram.input_represented x
  let xs := (mapProgram.args x).head
  obtain ⟨finish, executed, updated⟩ := boundedMap_eval xs x.2 input.1
  refine ⟨_, ⟨xs, finish, ?_, updated⟩, rfl⟩
  change Mapped.applyMap xs x.2 _ = _
  rw [Mapped.applyMap_eq]
  simp only [ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, executed, Part.bind_some]

-- Increment below the limit, reach it exactly, and clip above it.
example : mapProgram.Returns (#[0, 3, 9], 4) #[1, 4, 4] := by
  obtain ⟨_, returned, result⟩ := mapProgram_correct (#[0, 3, 9], 4) trivial
  have result : _ = #[1, 4, 4] := result.trans (by
    apply Array.toList_inj.mp
    rw [Array.toList_map]
    rfl)
  exact result ▸ returned

example (limit : Nat) : mapProgram.Returns (#[], limit) #[] := by
  obtain ⟨_, returned, rfl⟩ := mapProgram_correct (#[], limit) trivial
  simpa using returned

end Complexity.Language.Examples.Traversal
