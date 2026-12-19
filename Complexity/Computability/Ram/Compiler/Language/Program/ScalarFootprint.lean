/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Input
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint

/-!
# One-word heap footprints for natural inputs

A scalar input uses the call frame and leaves only the allocator cursor in the
heap prefix. The width policy also bounds powers of the input, so a loop can
justify intermediate word values independently of its step budget.
-/

namespace Complexity.Program

open Language Ram.LanguageCompiler

/-- Overhead `k` admits the `(k + 1)`st power of the scalar at every allowed width. -/
theorem nat_pow_lt_word {n w k : Nat} (admitted : width k n ≤ w) :
    n ^ (k + 1) < 2 ^ w := by
  have fits : n < 2 ^ width 0 n :=
    RamInput.fits n (width 0 n) (width_base le_rfl) .here
  calc
    n ^ (k + 1) < (2 ^ width 0 n) ^ (k + 1) :=
      Nat.pow_lt_pow_left fits (Nat.succ_ne_zero k)
    _ = 2 ^ width k n := by
      rw [← Nat.pow_mul, Nat.mul_comm (width 0 n)]
      simp [width, Language.ArrayFunction.width]
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) admitted

/-- A doubled base width suffices for a counter bounded by the input squared. -/
theorem nat_sq_lt_word {n w : Nat} (admitted : width 1 n ≤ w) :
    n ^ 2 < 2 ^ w :=
  nat_pow_lt_word admitted

variable {β : Type*} [Output β] {program : Complexity.Program Nat β}
  {depth overhead : Nat} {cost : Nat → Nat}

/-- Measure a scalar program on eligible inputs with only the allocator cell
reserved. The body receives both eligibility and the input's word range. -/
theorem FootprintBound.of_nat_on {eligible : Nat → Prop}
    (body : ∀ n, eligible n → ∀ w, width overhead n ≤ w → n < 2 ^ w →
      ArenaMeasured program.source w 1 depth (program.source.body program.fn)
        (fun _ control _ steps => ∃ value, control = .returned value ∧ steps ≤ cost n)
        ⟨program.args n, Input.heap n⟩ 1) :
    program.FootprintBound depth overhead cost (fun _ => 1) eligible := by
  intro n allowed w admitted
  have base := width_base admitted
  have input := RamInput.arena n w base
  refine ⟨input.cursor_le, ?_, body n allowed w admitted (RamInput.fits n w base .here)⟩
  exact ⟨HeapRep.empty _ _ _, input.cursor_pos, Nat.le_refl 1,
    input.cursor_le.trans_lt input.limit_lt, input.cursor_eq, input.storedReserved⟩

/-- Measure a scalar program with only the allocator cell reserved. The body
must return within its budget for every input and every admitted width. -/
theorem FootprintBound.of_nat
    (body : ∀ n w : Nat, width overhead n ≤ w → n < 2 ^ w →
      ArenaMeasured program.source w 1 depth (program.source.body program.fn)
        (fun _ control _ steps => ∃ value, control = .returned value ∧ steps ≤ cost n)
        ⟨program.args n, Input.heap n⟩ 1) :
    program.FootprintBound depth overhead cost (fun _ => 1) :=
  FootprintBound.of_nat_on fun n _ => body n

end Complexity.Program
