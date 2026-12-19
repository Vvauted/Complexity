/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Budget
import Complexity.Computability.Ram.Compiler.Language.Realization.RangeMono

/-!
# A fixed instruction budget with code literals

Inspect the entry and its callees once, at a sufficient word width.
For asymptotic bounds the width policy can absorb that constant using
one multiplier for all inputs. Finite-machine launches still require
evidence at the actual width.
-/

namespace Complexity.Program

open Ram.LanguageCompiler

universe u v
variable {α : Type u} [Input α] [RamInput α]

/-- A fixed allowance for code literals. The base factor is already at
least three, including on an empty input. -/
def literalOverhead (bits : Nat) : Nat := (bits - 1) / 3

/-- The same global multiplier accommodates all code literals that fit
at `bits`, at every width permitted for any registered input. -/
theorem literal_width {bits w : Nat} {x : α}
    (admitted : width (literalOverhead bits) x ≤ w) : bits ≤ w := by
  let xs := RamInput.words x
  have log : 1 ≤ Nat.log2 (xs.size + ArrayFunction.inputMax xs + 2) := by
    apply (Nat.le_log2 (by omega)).mpr
    change 2 ≤ _
    omega
  have base : 3 ≤ ArrayFunction.inputWordWidth xs + 1 := by
    unfold ArrayFunction.inputWordWidth
    omega
  have enough := Nat.mul_le_mul_left (literalOverhead bits + 1) base
  change (literalOverhead bits + 1) * (ArrayFunction.inputWordWidth xs + 1) ≤ w at admitted
  unfold literalOverhead at *
  omega

variable {β : Type v} [Output β] [ReservedBases α]
    {p : Complexity.Program α β} {valid : α → Prop} {post : α → β → Prop}

/-- Use the same closed set at every permitted width. Its source safety
and termination still come from the independent correctness theorem. -/
theorem Correct.static_footprint (correct : p.Correct valid post)
    (budget : FunctionBudget p.source p.fn) {bits : Nat}
    (cover : RangeClosedAt bits p.source p.fn) :
    p.FootprintBound budget.nesting.val (literalOverhead bits) (fun _ => budget.price.val - 2)
      RamInput.cursor valid :=
  correct.footprint_of_ranges budget fun _ _ _ admitted => cover.mono (literal_width admitted)

/-- Derive parsed bounds from a constant body price and a static certificate.
The default storage proof tries a single reserved word or the stated
space scale plus one word in either order. Supply a different affine
comparison for more complex layouts. -/
theorem TimeSpaceOParsed.of_staticBudget {space : α → Nat}
    (correct : p.Correct valid post) (budget : FunctionBudget p.source p.fn)
    (storage : ∃ a b : Nat, ∀ x, valid x → RamInput.cursor x ≤ a * space x + b := by
      first
      | refine ⟨0, 1, fun x _ => ?_⟩
        rw [Nat.zero_mul]
        exact Nat.le_refl 1
      | refine ⟨1, 1, fun x _ => ?_⟩
        rw [Nat.one_mul]
        first
        | exact Nat.le_refl _
        | rw [Nat.add_comm]
          exact Nat.le_refl _)
    (ranges : ∃ bits, RangeClosedAt bits p.source p.fn := by ram_source_some_width) :
    p.TimeSpaceOParsed some valid (fun _ => 1) space := by
  obtain ⟨_, cover⟩ := ranges
  exact TimeSpaceOParsed.of_budget_footprint budget (correct.static_footprint budget cover) storage

end Complexity.Program
