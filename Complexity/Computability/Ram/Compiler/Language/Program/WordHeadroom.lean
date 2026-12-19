/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Headroom

/-!
# Increment bounds from raw input words

A scalar limit stored after an array can bound a later traversal of the
updated array. Membership concerns the original encoding. The transfer
to new contents requires a separate bound on the transformation.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler.ArrayFunction

universe u

/-- Every word counted by the width policy has room for an increment. -/
theorem RamInput.word_succ_lt {α : Type u} [Input α] [RamInput α]
    {x : α} {v overhead w : Nat} (admitted : width overhead x ≤ w)
    (present : v ∈ RamInput.words x) : v + 1 < 2 ^ w := by
  have cell : v ≤ inputMax (RamInput.words x) :=
    List.le_max?_getD_of_mem (by simpa using present)
  have base := width_base admitted
  have bound := (size_add_max_lt_heapLimit base).trans (heapLimit_lt_word (width_pos base))
  omega

variable {β : Type u} [Input β] [Input.PrefixClosed β] [RamInput β]

/-- Prepending a natural array retains all raw words of the tail. -/
theorem RamInput.mem_arrayPrefix_of_mem_tail (a : Array Nat) {tail : β} {v : Nat}
    (present : v ∈ RamInput.words tail) : v ∈ RamInput.words (a, tail) := by
  change v ∈ RamInput.arrayWords (kind := .nat) (RamInput.cursor tail) a (RamInput.words tail)
  exact Array.mem_append.mpr (.inr (Array.mem_append.mpr (.inr present)))

/-- The first natural following an array can be incremented even at overhead zero. -/
theorem arrayPrefix_head_succ_lt {a : Array Nat} {c overhead w : Nat} {d : β}
    (admitted : width overhead (a, c, d) ≤ w) : c + 1 < 2 ^ w := by
  apply RamInput.word_succ_lt admitted
  apply RamInput.mem_arrayPrefix_of_mem_tail
  change c ∈ #[c] ++ RamInput.words d
  simp

/-- Transfer increment headroom to mapped cells using a bound only on actual inputs. -/
theorem map_succ_lt_of_le {α : Type u} {a : Array α} {f : α → Nat} {c bound : Nat}
    (room : c + 1 < bound) (cap : ∀ x ∈ a, f x ≤ c) :
    ∀ i (hi : i < (a.map f).size), (a.map f)[i] + 1 < bound := by
  intro i hi
  rw [Array.getElem_map]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (cap _ (Array.getElem_mem _))) room

end Complexity.Program
