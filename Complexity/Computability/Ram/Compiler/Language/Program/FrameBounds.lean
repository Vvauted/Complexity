/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint

/-!
# Physical frame bounds at input-dependent depth

Space comparisons use a common mathematical size for the heap and stack.
Code and stack capacity use the registered raw input scale instead. Both
comparisons count the entry frame even when the body makes no calls.
-/

namespace Complexity.Program

open Ram.LanguageCompiler

universe u v
variable {α : Type u} {β : Type v} [Input α] [Output β]

/-- Charge the compiled frame size for each level of nesting. The constant
term includes the entry frame, so the bound also holds at size zero. -/
theorem frameBudget_affine (p : Complexity.Program α β) {d n a b : Nat}
    (le : d ≤ a * n + b) :
    p.frameBudget d ≤ (a * Ram.ABI.frameSize (programControl p.source)) * n +
      p.frameBudget b := by
  unfold frameBudget
  rw [mul_right_comm a _ n, ← Nat.add_mul, ← Nat.add_assoc]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)

/-- Combine separate affine bounds on the heap prefix and call depth.
Only the depth coefficients are converted from frames to words. -/
theorem heap_add_frameBudget_affine (p : Complexity.Program α β)
    {heap d n ha hb a b : Nat}
    (heapLe : heap ≤ ha * n + hb) (depthLe : d ≤ a * n + b) :
    heap + p.frameBudget d ≤
      (ha + a * Ram.ABI.frameSize (programControl p.source)) * n +
        (hb + p.frameBudget b) := by
  rw [Nat.add_mul, Nat.add_add_add_comm]
  exact Nat.add_le_add heapLe (p.frameBudget_affine depthLe)

/-- Convert an affine bound in the registered word count to the degree-one
frame count required by `capacity_of_depth_le_pow`. -/
theorem depth_succ_le_pow_of_affine [RamInput α] {raw : α} {d a b : Nat}
    (le : d ≤ a * (RamInput.words raw).size + b) :
    d + 1 ≤ (a + b + 1) *
      ((RamInput.words raw).size + ArrayFunction.inputMax (RamInput.words raw) + 2) ^ 1 := by
  refine (Nat.add_le_add_right le 1).trans ?_
  rw [pow_one, Nat.add_assoc a b 1, Nat.add_mul, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left a (by omega))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Complexity.Program
