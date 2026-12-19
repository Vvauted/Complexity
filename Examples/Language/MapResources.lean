/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.MapProgram
import Examples.Language.TraversalPrice
import Complexity.Computability.Ram.Compiler.Language.Program.Budget
import Complexity.Computability.Ram.Compiler.Language.Program.Headroom
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-!
# Return the mutated array of an imported operation

The source wrapper calls the verified in-place map and returns its
original handle. The public array is observed at the final heap.
The measured call reuses the library function's source contract, word
ranges and size-dependent price under the actual import embedding.
-/

namespace Complexity.Language.Examples.Traversal

open Complexity.Program Ram.LanguageCompiler

private abbrev mapCharge (a : Array Nat) : {bound : Nat //
    ∀ limit w, width 0 (a, limit) ≤ w →
    ArenaReturns Mapped.program w (RamInput.cursor (a, limit)) 2 Mapped.applyMapBody
      ⟨mapProgram.args (a, limit), Input.heap (a, limit)⟩
      (RamInput.cursor (a, limit)) (RamInput.cursor (a, limit)) bound } := ⟨_, by
  intro limit w admitted
  have positive := ArrayFunction.width_pos (width_base admitted)
  have loaded := arrayPrefix_contents a limit
  have size : a.size < 2 ^ w := (arrayPrefix_ranges admitted).1
  have word : limit < 2 ^ w := RamInput.fits (a, limit) w (width_base admitted) (.there .here)
  arena_invoke_fixed using
    (boundedMap_realizable positive a (arrayPrefix_succ_lt admitted)),
    (boundedMap_total_frame a), (boundedMap_costBound a)
    via Mapped.imports.Implementation.embedding
  intro value heap post fits
  arena_return_step⟩

/-- Price inferred for the wrapper body, including its call and return. -/
def mapPrice (a : Array Nat) : Nat := (mapCharge a).val

/-- The wrapper carries the traversal's slope and adds a fixed charge.
In particular the bound depends on the input only through its size. -/
theorem mapPrice_affine (a : Array Nat) :
    mapPrice a = mapSlope * a.size + mapPrice #[] := by
  simp only [mapPrice]
  rw [callCost_eq_add, boundedMapBodyBound_affine a.size]
  conv => rhs; rhs; rw [callCost_eq_add]
  ac_rfl

/-- The wrapper calls the traversal, which calls increment.
The input arena is sufficient throughout. -/
theorem mapFootprint :
    mapProgram.DepthFootprintBound 0 (fun _ => 2) (fun x => mapPrice x.1)
      RamInput.cursor := by
  apply DepthFootprintBound.of_input
  rintro ⟨a, cap⟩ _ w admitted
  exact (mapCharge a).property cap w admitted

/-- Linear time and linear physical storage including the preloaded
array. The output refers to the updated object in that same storage. -/
theorem mapResources :
    mapProgram.TimeSpaceOParsed some (fun _ => True)
      (fun x => x.1.size) (fun x => x.1.size) := by
  apply TimeSpaceOParsed.of_input_space mapFootprint
  · exact fun x _ => arrayPrefix_size_le_words x.1 x.2
  · exact ⟨mapSlope, mapPrice #[], fun x _ => (mapPrice_affine x.1).le⟩
  · program_envelope =>
      rintro ⟨a, cap⟩ _
      rw [arrayPrefix_cursor]
      change 1 + a.size ≤ _
  · program_envelope

end Complexity.Language.Examples.Traversal
