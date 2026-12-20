/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.PeakCompiled
import Complexity.Computability.Ram.Compiler.Language.CallInputs
import Complexity.Computability.Ram.Compiler.Language.FunctionBudgetOn

/-!
# Work and nesting for maximum by bisection

The two subintervals share the same buffer. The first return restores the
heap needed by the second call. Both children reuse the available depth.
The work bound uses the same local toll as the measured execution.
-/

namespace Complexity.Language.Examples.Peak

open Ram.LanguageCompiler Complexity.BinarySplit

/-- Bound a call at a legal interval, including return-flag initialization.
The internal depth excludes the frame for this invocation. -/
theorem peak_bounds {xs : Buffer .nat} {h : Heap} {lo n : Nat} {a : Array Nat}
    (obs : xs.Contents h a) (bound : lo + n ≤ a.size) :
    FunctionWorkDepth Divide.program Divide.peakId
      (fun args heap => args = Divide.peak_args xs lo n ∧ heap = h)
      (fun _ _ => work toll n + 2) (fun _ _ => depth n) := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    apply FunctionWorkDepth.of_stmt
    rintro args heap ⟨same, kept⟩
    subst args heap
    by_cases two : 2 ≤ n
    · have left := ih _ (half_lt two) (lo := lo) (by omega)
      have right := ih _ (sub_half_lt two) (lo := lo + n / 2) (by omega)
      have room := depth_half two
      ram_source_calls using [(left, peak_total a), (right, peak_total a)]
      refine le_trans ?_ (work_half toll two)
      ram_bound [toll, layer]
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        ram_source_bounds simp [work_zero, work_one, toll, layer]

-- Local budget projections retain the work and nesting of each child.
private theorem packaged {xs : Buffer .nat} {h : Heap} {lo n : Nat} {a : Array Nat}
    (two : 2 ≤ n) (obs : xs.Contents h a) (bound : lo + n ≤ a.size) :
    StmtWorkDepth Divide.program Divide.peakBody ⟨Divide.peak_args xs lo n, h⟩
      (work toll n) (depth n) := by
  let first := FunctionBudgetOn.mk _ _ (peak_bounds (lo := lo) (n := n / 2) obs (by omega))
  let second := FunctionBudgetOn.mk _ _
    (peak_bounds (lo := lo + n / 2) (n := n - n / 2) obs (by omega))
  have room := depth_half two
  fail_if_success
    have short : first.work ≤ work toll (n / 2) + 1 := by ram_bound [toll, layer]
  fail_if_success
    have shallow : max first.depth second.depth + 1 ≤ depth n - 1 := by ram_bound
  ram_source_calls using [(first.property, peak_total a), (second.property, peak_total a)]
  refine le_trans ?_ (work_half toll two)
  ram_bound [toll, layer]

end Complexity.Language.Examples.Peak
