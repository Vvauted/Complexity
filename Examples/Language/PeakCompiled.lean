/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Peak
import Complexity.Computability.Recurrence.BinarySplit
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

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
  arena_return_step
  · have hi : lo < a.size := by omega
    exact ArenaReturns.read (obs.read hi) fits (small _ hi) (ArenaReturns.ret (small _ hi))
  · have two : 2 ≤ n := by omega
    obtain ⟨first, second⟩ := children two
    have room := depth_half two
    arena_invoke using first, (peak_total a)
    intro left middle post lf
    have same : middle = h := post.1
    subst middle
    arena_invoke using second, (peak_total a)
    intro right finish post rf
    arena_return_step⟩

/-- Local work with the two symbolic child prices set to zero. This
includes both call overheads even if a leaf only needs a single read. -/
def toll : Nat := (layer 0 0).val

theorem layer_le (x y : Nat) : (layer x y).val ≤ x + y + toll := by
  simp only [toll, layer, callCost, Ram.LocalCompiler.Function.callSteps_eq]
  omega

/-- The measured execution under a linear body price and a logarithmic
nesting bound. Empty and singleton intervals need no nested calls. -/
theorem measured {w limit cursor : Nat} {xs : Buffer .nat} {h : Heap}
    {a : Array Nat} {lo n : Nat} (width : 2 < 2 ^ w) (obs : xs.Contents h a)
    (bound : lo + n ≤ a.size) (fits : xs.length < 2 ^ w)
    (small : ∀ i (hi : i < a.size), a[i] < 2 ^ w) :
    Run w limit cursor xs h lo n (work toll n) := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases two : 2 ≤ n
    · refine ArenaReturns.mono
        ((layer (work toll (n / 2)) (work toll (n - n / 2))).property
          width obs bound fits small ?_) ((layer_le _ _).trans (work_half toll two))
      exact fun _ => ⟨ih _ (half_lt two) (by omega), ih _ (sub_half_lt two) (by omega)⟩
    · have leaf : work toll n = toll := by
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
      rw [leaf]
      exact (layer 0 0).property width obs bound fits small (fun hn => False.elim (two hn))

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
  have fits : xs.length < 2 ^ w := launch.arguments .here
  have small : ∀ i (hi : i < a.size), a[i] < 2 ^ w :=
    fun _ hi => (launch.arena.heapRep.read (obs.read hi)).2.2
  exact ArenaReturns.execute (measured launch.two_lt_wordBound obs bound fits small) (peak_total a)
    launch ⟨obs, bound⟩

end Complexity.Language.Examples.Peak
