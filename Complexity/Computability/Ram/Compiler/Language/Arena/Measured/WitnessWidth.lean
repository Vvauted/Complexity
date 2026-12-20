/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Init.Data.List.OfFn

/-!
# Sufficient widths for a measurement witness

A width at least as large as every value suffices for a finite family.
This conservative threshold serves an existence proof only. The word
width of an actual launch still needs its own justification.
-/

namespace Ram.LanguageCompiler.WitnessWidth

/-- Maximum of the values at valid indices, with zero for an empty family. -/
def maximum (n : Nat) (f : ∀ i : Nat, i < n → Nat) : Nat :=
  (List.ofFn fun i : Fin n => f i.val i.isLt).max?.getD 0

/-- A scalar at most the witness width fits strictly below the word limit. -/
theorem scalar_lt (v : Nat) {w : Nat} (sufficient : v ≤ w) : v < 2 ^ w :=
  Nat.lt_of_le_of_lt sufficient Nat.lt_two_pow_self

/-- The weak form for a scalar upper bound. -/
theorem scalar_le (v : Nat) {w : Nat} (sufficient : v ≤ w) : v ≤ 2 ^ w :=
  Nat.le_of_lt (scalar_lt v sufficient)

/-- All values fit, including values whose definition uses the index proof. -/
theorem all_lt (n : Nat) (f : ∀ i : Nat, i < n → Nat) {w : Nat}
    (sufficient : maximum n f ≤ w) : ∀ i (hi : i < n), f i hi < 2 ^ w := by
  intro i hi
  apply scalar_lt
  apply Nat.le_trans _ sufficient
  exact List.le_max?_getD_of_mem (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)

/-- The weak form for a finite family of upper bounds. -/
theorem all_le (n : Nat) (f : ∀ i : Nat, i < n → Nat) {w : Nat}
    (sufficient : maximum n f ≤ w) : ∀ i (hi : i < n), f i hi ≤ 2 ^ w :=
  fun i hi => Nat.le_of_lt (all_lt n f sufficient i hi)

end Ram.LanguageCompiler.WitnessWidth
