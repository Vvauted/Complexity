/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.ArrayFunction.Input
import Complexity.Computability.Ram.Compiler.Language.Session.Regions

/-!
# Admission for a preloaded array and a stack in the upper half

A bound on the actual input cells establishes the input policy. A
separate width bound for emitted code and the requested number of
frames establishes capacity. The array can be restricted to its exact
prefix, even when the sole object has length zero.
-/

namespace Ram.LanguageCompiler.ArrayFunction

open Complexity.Language Complexity.Language.ArrayFunction

/-- Convert an arithmetic bound on length and payload into the extra
bit required by the fixed array layout. -/
theorem input_width_of_cells {xs : Array Nat} {upper w : Nat}
    (cells : ∀ j (hj : j < xs.size), xs[j] ≤ upper)
    (fit : 2 * (xs.size + upper + 2) < 2 ^ w) :
    1 + inputWordWidth xs ≤ w := by
  have small : inputMax xs ≤ upper := by
    unfold inputMax
    cases found : xs.toList.max? with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp (List.max?_mem found)
      rw [Array.getElem_toList] at eq
      exact eq ▸ cells j (by simpa using hj)
  unfold inputWordWidth
  have low := Nat.log2_self_le (n := xs.size + inputMax xs + 2) (by omega)
  by_contra bad
  have le := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show w ≤ Nat.log2 (xs.size + inputMax xs + 2) + 1 by omega)
  rw [pow_succ] at le
  omega

/-- The input and its metadata occupy exactly the seeded prefix.
The zero-length case still needs the base address to fit. -/
theorem input_arenaRep_prefix {xs : Array Nat} {w : Nat}
    (width : 1 + inputWordWidth xs ≤ w) :
    ArenaRep (placement w) (cursor xs) (cursor xs) (inputHeap xs) (entry w xs) := by
  have arena := input_arenaRep width
  apply arena.restrict_limit le_rfl arena.cursor_le
  intro id obj _ _
  unfold placement cursor
  rw [Word.ofNat_toNat_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt (width_pos width)))]
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- A logarithmic threshold for an arbitrary raw program and slot.
Depth counts frames below the initial invocation. -/
theorem capacity_of_log2 {signatures : List Signature}
    {pg : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {depth w : Nat}
    (wide : Nat.log2 (max (lowerCode pg fn).length
      ((depth + 1) * ABI.frameSize (programControl pg))) + 2 ≤ w) :
    FunctionCapacity pg fn w depth (heapLimit w) := by
  let demand := max (lowerCode pg fn).length ((depth + 1) * ABI.frameSize (programControl pg))
  change Nat.log2 demand + 2 ≤ w at wide
  have pos : 0 < w := by omega
  have room : demand < heapLimit w :=
    (Nat.lt_log2_self (n := demand)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : Nat.log2 demand + 1 ≤ w - 1))
  refine ⟨pos, ((Nat.le_max_left _ _).trans_lt room).trans (heapLimit_lt_word pos), ?_⟩
  apply (Nat.add_lt_add_left ((Nat.le_max_right _ _).trans_lt room) (heapLimit w)).trans_eq
  unfold heapLimit
  rw [← Nat.two_pow_succ, Nat.sub_add_cancel pos]

end Ram.LanguageCompiler.ArrayFunction
