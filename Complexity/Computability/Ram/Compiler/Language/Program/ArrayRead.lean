/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Input
import Complexity.Computability.Ram.Compiler.Language.Program.InputResources
import Complexity.Computability.Ram.Compiler.Language.Buffer.GetD.Ready

/-!
# Defaulted reads from a preloaded word array

A parser can constrain a word read from the input. Range and storage facts below
follow directly from the registered array layout and hence hold even on raw
inputs outside the parser domain. They apply to the initial heap only.
-/

namespace Complexity.Program.RamInput

open Language Ram.LanguageCompiler
open Ram.LanguageCompiler.ArrayFunction

/-- Reading a word with default zero always returns a representable value. -/
theorem array_getD_zero_fits (xs : Array Nat) {overhead w : Nat}
    (admitted : width overhead xs ≤ w) (index : Nat) :
    xs.getD index 0 < 2 ^ w := by
  have contents : (Input.args xs).head.Contents (Input.heap xs) xs := Input.represented xs
  exact getD_fits xs admitted contents index 0 (Nat.two_pow_pos w)

/-- The preloaded array leaves room for as many cells as any one of its
words requests, including the default zero for an absent length field. -/
theorem array_reserve_getD (xs : Array Nat) {overhead w : Nat}
    (admitted : width overhead xs ≤ w) (index : Nat) :
    cursor xs + xs.getD index 0 ≤ heapLimit w := by
  have room : xs.size + inputMax xs + 2 < heapLimit w :=
    size_add_max_lt_heapLimit (width_base admitted)
  have bound : xs.getD index 0 ≤ inputMax xs := by
    by_cases h : index < xs.size
    · simpa only [Array.getD, dif_pos h] using cell_le_inputMax xs index h
    · simp [Array.getD, h]
  change xs.size + 1 + xs.getD index 0 ≤ heapLimit w
  omega

/-- Read an arbitrary slot of the initial array with a word-sized default.
The selected path returns its actual value, with heap and cursor unchanged. -/
theorem array_getD_measured (xs : Array Nat) {overhead w limit depth : Nat}
    (admitted : width overhead xs ≤ w) (index fallback : Nat)
    (indexFits : index < 2 ^ w) (fallbackFits : fallback < 2 ^ w) :
    ArenaMeasured Language.Buffer.GetD.program w limit depth
      (Language.Buffer.GetD.program.body Language.Buffer.GetD.getNatId)
      (fun finish control finalCursor _ => ∃ returned, control = .returned returned ∧
        returned = xs.getD index fallback ∧ finish.heap = Input.heap xs ∧
        finalCursor = cursor xs)
      ⟨Language.Buffer.GetD.getNat_args (Input.args xs).head index fallback, Input.heap xs⟩
      (cursor xs) := by
  have contents : (Input.args xs).head.Contents (Input.heap xs) xs := Input.represented xs
  have fits : EnvFits w (Input.args xs) := RamInput.fits xs w (width_base admitted)
  exact Buffer.GetD.getNat_arenaMeasured xs index fallback _ _ contents (fits .here)
    indexFits fallbackFits (getD_fits xs admitted contents index fallback fallbackFits)

end Complexity.Program.RamInput
