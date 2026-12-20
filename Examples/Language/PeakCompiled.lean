/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Peak
import Complexity.Computability.Recurrence.BinarySplit
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BodyToll

/-!
# Compiled maximum by bisection

Both subcalls use the same buffer, cursor and available stack. Their
instruction budgets add. The first call's source contract recovers the
heap for the second call. The terminal comparison uses each returned
value's range on that very execution.
-/

namespace Complexity.Language.Examples.Peak

open Ram.LanguageCompiler Complexity.BinarySplit

/-- The price covers the body below the current frame. -/
abbrev Run (w limit cursor : Nat) (xs : Buffer .nat) (h : Heap) (lo n price : Nat) :=
  ArenaReturns Divide.program w limit (depth n) Divide.peakBody
    ⟨Divide.peak_args xs lo n, h⟩ cursor cursor price

/-- A uniform one-level envelope with two symbolic child prices.
Choose the charge before introducing the array, offsets or word width. -/
def layer (x y : Nat) : { bound : Nat // ∀ {w limit cursor : Nat}
    {xs : Buffer .nat} {h : Heap} {a : Array Nat} {lo n : Nat},
    2 < 2 ^ w → xs.Contents h a → lo + n ≤ a.size → xs.length < 2 ^ w →
    (∀ i (hi : i < a.size), a[i] < 2 ^ w) →
    (2 ≤ n → Run w limit cursor xs h lo (n / 2) x ∧
      Run w limit cursor xs h (lo + n / 2) (n - n / 2) y) →
    Run w limit cursor xs h lo n bound } := ⟨_, by
  intro w limit cursor xs h a lo n width obs bound fits small children
  have size := obs.size_eq
  unfold Run
  arena_return_step +reads
  · have hi : lo < a.size := by omega
    arena_return_step +reads using [obs.read hi]
  · have two : 2 ≤ n := by omega
    obtain ⟨first, second⟩ := children two
    have room := depth_half two
    arena_call using first, (peak_total a)
    arena_call using second, (peak_total a)⟩

/-- The body charge includes both recursive call overheads and their
initialization. The induction pays for the two child bodies separately. -/
def toll : Nat := body_toll% Divide.program Divide.peakId

theorem layer_le (x y : Nat) : (layer x y).val ≤ x + y + toll := by
  change (layer x y).val ≤ x + y + (layer 0 0).val
  simp only [layer, callCost, Ram.LocalCompiler.Function.callSteps_eq]
  omega

/-- The measured execution under a linear body price and a logarithmic
nesting bound. Empty and singleton intervals need no nested calls. -/
theorem measured {w limit cursor : Nat} {xs : Buffer .nat} {h : Heap}
    {a : Array Nat} {lo n : Nat} (width : 2 < 2 ^ w) (obs : xs.Contents h a)
    (bound : lo + n ≤ a.size) (fits : xs.length < 2 ^ w)
    (small : ∀ i (hi : i < a.size), a[i] < 2 ^ w) :
    Run w limit cursor xs h lo n (work toll n) := by
  have size := obs.size_eq
  induction n using Nat.strong_induction_on generalizing lo with
  | h n =>
    by_cases two : 2 ≤ n
    · have room := depth_half two
      arena_measure +calls recursive (peak_total a)
      case budget =>
        refine le_trans ?_ (work_half toll two)
        ram_bound [toll]
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · rw [work_zero]
        arena_measure
        case budget => ram_bound [toll]
      · rw [work_one]
        have hi : lo < a.size := bound
        arena_measure using [obs.read hi]
        case budget => ram_bound [toll]

/-- Includes the launch, initialization and halt. -/
def price (n : Nat) : Nat :=
  Ram.LocalCompiler.Function.callSteps (programControl Divide.program)
    (lowerFunc Divide.program Divide.peakId) (work toll n + 2) + 1

/-- A single input-independent slope also covers the empty interval. -/
theorem price_linear (n : Nat) : price n ≤ 2 * toll * n + price 0 := by
  have le := work_le toll n
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 2 n toll] at le
  simp only [price, Ram.LocalCompiler.Function.callSteps_eq, work_zero]
  omega

/-- A real machine execution returning a maximum while preserving
the input heap. The outer frame sits above the preloaded arena. -/
theorem execute {w limit cursor lo n : Nat} {xs : Buffer .nat}
    {placement : Nat → Ram.Word w} {h : Heap} {entry : Ram.Source.State w}
    {a : Array Nat} (obs : xs.Contents h a) (bound : lo + n ≤ a.size)
    (launch : FunctionArenaLaunch Divide.program Divide.peakId (depth n) limit placement
      (Divide.peak_args xs lo n) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Divide.program Divide.peakId (depth n) limit placement
        (Divide.peak_args xs lo n) h entry,
      (outcome.heap = h ∧ IsPeak a lo n outcome.value) ∧ outcome.cursor = cursor ∧
      outcome.result.steps ≤ price n := by
  ram_execute launch using (measured (a := a)), peak_total a

end Complexity.Language.Examples.Peak
