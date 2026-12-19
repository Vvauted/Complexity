/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.StagedMap
import Examples.Language.MapContract
import Examples.Language.TraversalPrice
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.Program.Budget
import Complexity.Computability.Ram.Compiler.Language.Program.WordHeadroom

/-!
# Consecutive calls on a changing view

Use the first postcondition to supply the second snapshot. The original
input width covers each initial increment and an increment of the first
cap, which bounds every value the second call can read.
-/

namespace Complexity.Language.Examples.Traversal

open Complexity.Program Ram.LanguageCompiler

private abbrev stagedCharge (a : Array Nat) (c : Nat) : {bound : Nat //
    ∀ d w, width 0 (a, c, d) ≤ w →
    ArenaReturns Staged.program w (RamInput.cursor (a, c, d)) 2 Staged.mapTwiceBody
      ⟨stagedProgram.args (a, c, d), Input.heap (a, c, d)⟩
      (RamInput.cursor (a, c, d)) (RamInput.cursor (a, c, d)) bound } := ⟨_, by
  intro d w admitted
  have positive := ArrayFunction.width_pos (width_base admitted)
  have loaded := arrayPrefix_contents a (c, d)
  have room := arrayPrefix_head_succ_lt admitted
  ram_arguments using stagedProgram.args_fit admitted
  arena_invoke_fixed contract (mapContract positive a (arrayPrefix_succ_lt admitted))
    via Staged.imports.Implementation.embedding
  rintro _ middle ⟨updated, _⟩ _
  arena_invoke_fixed contract (mapContract positive (a.map fun x => min (x + 1) c)
    (map_succ_lt_of_le room fun _ _ => Nat.min_le_right _ _))
    via Staged.imports.Implementation.embedding
  intro _ finish _ _
  arena_return_step⟩

/-- The inferred price initially mentions the intermediate array. -/
def stagedPrice (a : Array Nat) (c : Nat) : Nat := (stagedCharge a c).val

/-- The first pass preserves size. Both limits disappear from the price. -/
theorem stagedPrice_affine (a : Array Nat) (c : Nat) :
    stagedPrice a c = (mapSlope + mapSlope) * a.size + stagedPrice #[] 0 := by
  simp only [stagedPrice, Array.size_map, Nat.add_mul]
  rw [callCost_eq_add, callCost_eq_add, boundedMapBodyBound_affine a.size]
  conv => rhs; rhs; rw [callCost_eq_add, callCost_eq_add]
  ac_rfl

/-- Only one call and its increment helper can be live at once. -/
theorem stagedFootprint :
    stagedProgram.DepthFootprintBound 0 (fun _ => 2) (fun x => stagedPrice x.1 x.2.1)
      RamInput.cursor := by
  apply DepthFootprintBound.of_input
  rintro ⟨a, c, d⟩ _ w admitted
  exact (stagedCharge a c).property d w admitted

/-- Both passes run in linear time within the preloaded storage. -/
theorem stagedResources :
    stagedProgram.TimeSpaceOParsed some (fun _ => True)
      (fun x => x.1.size) (fun x => x.1.size) := by
  apply TimeSpaceOParsed.of_input_space stagedFootprint
  · exact fun x _ => arrayPrefix_size_le_words x.1 x.2
  · program_envelope =>
      intro x _
      rw [stagedPrice_affine]
  · program_envelope =>
      rintro ⟨a, c, d⟩ _
      rw [arrayPrefix_cursor]
      change 1 + a.size ≤ _
  · program_envelope

end Complexity.Language.Examples.Traversal
