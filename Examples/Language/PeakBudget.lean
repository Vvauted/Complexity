/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.PeakCompiled
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.ArrayFunction.Input
import Complexity.Computability.Ram.Compiler.Language.LocalCalls

/-!
# Work and nesting for maximum by bisection

The two subintervals share the same buffer. The first return restores the
heap needed by the second call. Both children reuse the available depth.
The work bound uses the same local toll as the measured execution.
-/

namespace Complexity.Language.Examples.Peak

open Ram.LanguageCompiler Complexity.BinarySplit

open Ram.LanguageCompiler.ArrayFunction in
/-- Bound a call at a legal interval, including return-flag initialization.
The internal depth excludes the frame for this invocation. -/
theorem peak_bounds {xs : Buffer .nat} {h : Heap} {lo n : Nat} {a : Array Nat}
    (obs : xs.Contents h a) (bound : lo + n ≤ a.size) :
    FunctionWorkDepth Divide.program Divide.peakId
      (fun args heap => args = Divide.peak_args xs lo n ∧ heap = h)
      (fun _ _ => work toll n + 2) (fun _ _ => depth n) := by
  apply FunctionWorkDepth.of_stmt
  rintro args heap ⟨same, kept⟩
  subst args heap
  -- The body allocates nothing. Its conditional bounds need only one
  -- measurement at a width that fits the entire borrowed view.
  have width : 2 ≤ 1 + inputWordWidth a := Nat.add_le_add_left (inputWordWidth_pos a) 1
  have fits := size_lt_word (xs := a) le_rfl
  rw [obs.size_eq] at fits
  have run := measured (limit := 0) (cursor := 0) (width.trans_lt Nat.lt_two_pow_self)
    obs bound fits (cell_lt_word le_rfl)
  exact ArenaReturns.workDepth run

/-- A conditional bound does not supply the word fit for a real launch.
The sole cell here is one larger than the largest word at width `w`. -/
theorem no_launch_oversized_singleton {w : Nat} {xs : Buffer .nat} {h : Heap} (obs : xs.Contents h #[2 ^ w])
    {limit cursor : Nat} {place : Nat → Ram.Word w} {entry : Ram.Source.State w} :
    ¬ FunctionArenaLaunch Divide.program Divide.peakId (depth 1) limit place
        (Divide.peak_args xs 0 1) h cursor entry := by
  intro launch
  have bad : 2 ^ w < 2 ^ w :=
    (launch.arena.heapRep.read (obs.read (index := 0) Nat.zero_lt_one)).2.2
  exact (Nat.lt_irrefl _) bad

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
  have right := second.property
  have left := first.property
  ram_source_calls +local using [peak_total a]
  refine le_trans ?_ (work_half toll two)
  ram_bound [toll, layer]

end Complexity.Language.Examples.Peak
