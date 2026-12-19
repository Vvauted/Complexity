/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayInput

/-!
# Base addresses of preloaded objects

An empty buffer has no cell whose address can witness a reservation bound.
The standard layouts bound even these bases by the initial cursor, independently
of the word width used to encode the addresses.
-/

namespace Complexity.Program

open Language

universe u

/-- Every registered object starts at or before the initial cursor. This includes
empty objects and is separate from the width conditions for a valid launch. -/
class ReservedBases (α : Type u) [Input α] [RamInput α] : Prop where
  /-- Bound the base of an object identified by a successful heap lookup. -/
  base (raw : α) (w : Nat) {id : Nat} {obj : HeapObject}
      (found : (Input.heap raw).objects[id]? = some obj) :
      (RamInput.placement raw w id).toNat ≤ RamInput.cursor raw

namespace ReservedBases

private theorem encoded_le (w n : Nat) : (BitVec.ofNat w n).toNat ≤ n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_le _ _

instance nat : ReservedBases Nat where
  base _ w := fun _ => encoded_le w 1

instance bool : ReservedBases Bool where
  base _ w := fun _ => encoded_le w 1

instance unit : ReservedBases Unit where
  base _ w := fun _ => encoded_le w 1

instance arrayNat : ReservedBases (Array Nat) where
  base xs w := fun _ => (encoded_le w 1).trans (Nat.le_add_left 1 xs.size)

instance arrayBool : ReservedBases (Array Bool) where
  base xs w := by
    intro id obj _
    change (Function.update (fun _ : Nat => BitVec.ofNat w 1) 0
      (BitVec.ofNat w 1) id).toNat ≤ 1 + xs.size
    by_cases h : id = 0
    · rw [h, Function.update_self]
      exact (encoded_le w 1).trans (Nat.le_add_right _ _)
    · rw [Function.update_of_ne h]
      exact (encoded_le w 1).trans (Nat.le_add_right _ _)

variable {β : Type u} [Input β] [RamInput β] [ReservedBases β]

instance natProd : ReservedBases (Nat × β) where
  base x w := fun found => base x.2 w found

instance boolProd : ReservedBases (Bool × β) where
  base x w := fun found => base x.2 w found

instance unitProd : ReservedBases (Unit × β) where
  base x w := fun found => base x.2 w found

private theorem appendBase (kind : CellTy) (xs : Array (CellValue kind)) (tail : β)
    (w : Nat) {id : Nat} {obj : HeapObject}
    (found : (Input.arrayHeap kind (Input.heap tail) xs).objects[id]? = some obj) :
    (Function.update (RamInput.placement tail w) (Input.heap tail).objects.size
      (BitVec.ofNat w (RamInput.cursor tail)) id).toNat ≤ RamInput.cursor tail + xs.size := by
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  by_cases fresh : id = (Input.heap tail).objects.size
  · rw [fresh, Function.update_self]
    exact encoded_le _ _
  · rw [Function.update_of_ne fresh]
    apply base tail w (obj := obj)
    simpa only [Input.arrayHeap, Array.getElem?_push, if_neg fresh] using found

variable [Input.PrefixClosed β]

instance arrayNatProd : ReservedBases (Array Nat × β) where
  base x w := fun found => appendBase .nat x.1 x.2 w found

instance arrayBoolProd : ReservedBases (Array Bool × β) where
  base x w := fun found => appendBase .bool x.1 x.2 w found

end ReservedBases
end Complexity.Program
