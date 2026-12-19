/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayPrefix
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayInputResources

/-!
# Arithmetic on preloaded natural cells

An arbitrary registered heap can be read at the base width. An extra bit then
covers the sum of two such reads. A canonical array prefix contributes its
cells directly to the width scale, so even the base policy covers increments.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler.ArrayFunction

universe u

namespace RamInput

variable {α : Type u} [Input α] [RamInput α] {x : α} {overhead w : Nat}
    {xs ys : Buffer .nat} {i j v z : Nat}

private theorem read_half (large : 1 ≤ overhead) (admitted : width overhead x ≤ w)
    (read : (Input.heap x).read xs i = .ok v) : v < 2 ^ (w - 1) := by
  have extra := width_extraBit large admitted
  have smaller : width 0 x ≤ w - 1 := by
    simp only [width, Language.ArrayFunction.width, Nat.one_mul, Nat.zero_add]
    omega
  exact read_fits x smaller read

/-- One extra bit covers an increment even when the layout does not list
the observed cell among its raw words. -/
theorem read_succ_lt (large : 1 ≤ overhead) (admitted : width overhead x ≤ w)
    (read : (Input.heap x).read xs i = .ok v) : v + 1 < 2 ^ w := by
  have half := read_half large admitted read
  exact Nat.lt_of_le_of_lt half (heapLimit_lt_word (width_pos (width_base admitted)))

/-- The buffers may overlap. Using the same read twice bounds doubling. -/
theorem read_add_lt (large : 1 ≤ overhead) (admitted : width overhead x ≤ w)
    (left : (Input.heap x).read xs i = .ok v)
    (right : (Input.heap x).read ys j = .ok z) : v + z < 2 ^ w := by
  have sum := Nat.add_lt_add (read_half large admitted left) (read_half large admitted right)
  rwa [← Nat.two_pow_succ, Nat.sub_add_cancel (width_pos (width_base admitted))] at sum

end RamInput

/-- The canonical prefix stores every cell in the width data. Even overhead
zero leaves room for an increment, independently of the tail layout. -/
theorem arrayPrefix_succ_lt {β : Type u} [Input β] [Input.PrefixClosed β] [RamInput β]
    {xs : Array Nat} {tail : β} {overhead w : Nat}
    (admitted : width overhead (xs, tail) ≤ w) :
    ∀ i (hi : i < xs.size), xs[i] + 1 < 2 ^ w := by
  intro i hi
  have present : xs[i] ∈ (RamInput.words (xs, tail)).toList := by
    change xs[i] ∈ (RamInput.arrayWords (kind := .nat) (RamInput.cursor tail) xs
      (RamInput.words tail)).toList
    simp only [RamInput.arrayWords, Array.toList_append, Array.toList_map, List.mem_append]
    exact Or.inr (Or.inl (List.mem_map.mpr ⟨xs[i], Array.getElem_mem_toList hi, rfl⟩))
  have cell : xs[i] ≤ inputMax (RamInput.words (xs, tail)) :=
    List.le_max?_getD_of_mem present
  have base := width_base admitted
  have bound := (size_add_max_lt_heapLimit base).trans (heapLimit_lt_word (width_pos base))
  omega

end Complexity.Program
