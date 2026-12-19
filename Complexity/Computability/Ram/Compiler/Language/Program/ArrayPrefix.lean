/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayInput
import Complexity.Computability.Ram.Compiler.Language.Program.InputResources

/-!
# A preloaded natural array followed by other arguments

The first argument views the whole array in the packed input heap. Its length
and cell ranges follow from the registered argument and read guarantees.
The array extends the tail's reservation by its size, even when the tail
already has objects. For an object-free tail the appended object is the only
one, so its base is bounded by the cursor even when it occupies no cells.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler

universe u

variable {β : Type u} [Input β] [Input.PrefixClosed β]

/-- The actual first argument observes the supplied array in the initial heap. -/
theorem arrayPrefix_contents (xs : Array Nat) (tail : β) :
    (Input.args (xs, tail)).head.Contents (Input.heap (xs, tail)) xs :=
  Input.arrayBuffer_contents .nat (Input.heap tail) xs

/-- The first argument spans the entire array. -/
theorem arrayPrefix_length (xs : Array Nat) (tail : β) :
    (Input.args (xs, tail)).head.length = xs.size := rfl

variable [RamInput β]

/-- At every admitted width the descriptor length and each in-bounds read
fit a word. No extra overhead bit is needed. -/
theorem arrayPrefix_ranges {xs : Array Nat} {tail : β} {overhead w : Nat}
    (admitted : width overhead (xs, tail) ≤ w) :
    xs.size < 2 ^ w ∧ ∀ i (hi : i < xs.size), xs[i] < 2 ^ w := by
  refine ⟨RamInput.fits (xs, tail) w (width_base admitted) .here, ?_⟩
  intro i hi
  exact RamInput.read_fits (xs, tail) admitted ((arrayPrefix_contents xs tail).read hi)

/-- The raw width data include every cell, even for a query into a short slice. -/
theorem arrayPrefix_size_le_words (xs : Array Nat) (tail : β) :
    xs.size ≤ (RamInput.words (xs, tail)).size := by
  change xs.size ≤ (RamInput.arrayWords (kind := .nat) (RamInput.cursor tail) xs
    (RamInput.words tail)).size
  simp only [RamInput.arrayWords, Array.size_append, Array.size_map]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

/-- The array occupies the interval starting at the tail's first free address. -/
theorem arrayPrefix_cursor (xs : Array Nat) (tail : β) :
    RamInput.cursor (xs, tail) = RamInput.cursor tail + xs.size := rfl

/-- With an object-free tail the sole object starts at the encoded old cursor.
Even for an empty array, where cell bounds give no information, this base is
at most the new cursor. The inequality holds at arbitrary widths. -/
theorem arrayPrefix_empty_base (xs : Array Nat) (tail : β) (w : Nat)
    (empty : (Input.heap tail).objects = #[]) :
    ∀ {id obj}, (Input.heap (xs, tail)).objects[id]? = some obj →
      (heapObjectWords (RamInput.placement (xs, tail) w) obj).size = 0 →
      (RamInput.placement (xs, tail) w id).toNat ≤ RamInput.cursor (xs, tail) := by
  intro id obj found _
  have fresh : id = (Input.heap tail).objects.size := by
    have bound := (Array.getElem?_eq_some_iff.mp found).choose
    change id < (Input.arrayHeap .nat (Input.heap tail) xs).objects.size at bound
    rw [Input.arrayHeap_size, empty] at bound
    rw [empty]
    exact Nat.lt_one_iff.mp bound
  rw [fresh, arrayPrefix_cursor]
  change (Function.update (RamInput.placement tail w) (Input.heap tail).objects.size
    (BitVec.ofNat w (RamInput.cursor tail)) (Input.heap tail).objects.size).toNat ≤ _
  rw [Function.update_self, BitVec.toNat_ofNat]
  exact (Nat.mod_le _ _).trans (Nat.le_add_right _ _)

end Complexity.Program
