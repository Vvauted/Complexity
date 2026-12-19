/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Verification.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return

/-!
# Two-ended scan of a buffer

Discard zeros from either end and return the width of the remaining
interval. Every continuing branch shortens the interval. Finding two
nonzero endpoints stops the scan without a further guard.
-/

namespace Complexity.Language.Examples.Trim

open Ram.LanguageCompiler

source_program Strip where
  def width (xs : Buffer Nat) : Nat := do
    let mut left := 0
    let mut right := xs.length
    while left < right do
      let front ← xs.get left
      if front == 0 then
        left := left + 1
      else
        let back ← xs.get (right - 1)
        if back == 0 then
          right := right - 1
        else
          return right - left
    return 0

open Strip.width_loop1

/-- Every nonzero entry lies in the half-open interval. -/
def Covers (a : Array Nat) (lo hi : Nat) : Prop :=
  ∀ i (inside : i < a.size), a[i] ≠ 0 → lo ≤ i ∧ i < hi

/-- Minimum width among intervals containing every nonzero entry. -/
def MinimumWidth (a : Array Nat) (answer : Nat) : Prop :=
  (∃ lo hi, lo ≤ hi ∧ hi ≤ a.size ∧ Covers a lo hi ∧ answer = hi - lo) ∧
    ∀ lo hi, Covers a lo hi → answer ≤ hi - lo

private theorem strip_left {a : Array Nat} {lo hi : Nat} (covered : Covers a lo hi)
    (inside : lo < a.size) (zero : a[lo] = 0) : Covers a (lo + 1) hi := by
  intro i h nz
  have ne : i ≠ lo := by rintro rfl; exact nz zero
  have := covered i h nz
  omega

private theorem strip_right {a : Array Nat} {lo hi : Nat} (covered : Covers a lo hi)
    (inside : hi - 1 < a.size) (zero : a[hi - 1] = 0) : Covers a lo (hi - 1) := by
  intro i h nz
  have ne : i ≠ hi - 1 := by intro eq; subst i; exact nz zero
  have := covered i h nz
  omega

private theorem minimal {a : Array Nat} {lo hi : Nat} (covered : Covers a lo hi)
    (lt : lo < hi) (le : hi ≤ a.size)
    (front : a[lo]'(by omega) ≠ 0) (back : a[hi - 1]'(by omega) ≠ 0) :
    MinimumWidth a (hi - lo) := by
  refine ⟨⟨lo, hi, lt.le, le, covered, rfl⟩, ?_⟩
  intro i j other
  have := other lo (by omega) front
  have := other (hi - 1) (by omega) back
  omega

private def frame (xs : Buffer .nat) (h : Heap) (ends : Nat × Nat) :
    State [.nat, .nat, .buffer .nat] :=
  ⟨View.symm (ends.2, ends.1, xs, ()), h⟩

private def coversAt (xs : Buffer .nat) (h : Heap) (a : Array Nat)
    (ends : Nat × Nat) (s : State [.nat, .nat, .buffer .nat]) : Prop :=
  s = frame xs h ends ∧ ends.1 ≤ ends.2 ∧ ends.2 ≤ a.size ∧ Covers a ends.1 ends.2

/-- The active state has both indices in range. On the two continuing
paths the same rank decreases for opposite reasons. -/
def scan (xs : Buffer .nat) (h : Heap) (a : Array Nat) (obs : xs.Contents h a) :
    RankedLoop Strip.program Guard Body (Nat × Nat) where
  invariant := coversAt xs h a
  active := fun ends s => coversAt xs h a ends s ∧ ends.1 < ends.2
  rank := fun ends => ends.2 - ends.1
  normal := fun s => s.heap = h ∧ MinimumWidth a 0
  returned := fun value s => s.heap = h ∧ MinimumWidth a value
  test := by
    rintro ⟨lo, hi⟩ _ ⟨rfl, le, top, covered⟩
    change lo ≤ hi at le
    simp only [Guard, TotalWP.letPrim_iff, TotalWP.ret_iff]
    split <;> rename_i test
    · have lt : lo < hi := of_decide_eq_true test
      exact ⟨⟨rfl, le, top, covered⟩, lt⟩
    · have lt : ¬ lo < hi := fun h => test (decide_eq_true h)
      exact ⟨rfl, ⟨lo, hi, le, top, covered, by omega⟩, fun _ _ _ => Nat.zero_le _⟩
  advance := by
    rintro ⟨lo, hi⟩ _ ⟨⟨rfl, _, top, covered⟩, lt⟩
    change lo < hi at lt
    change hi ≤ a.size at top
    have front : lo < a.size := by omega
    have back : hi - 1 < a.size := by omega
    simp only [Body, TotalWP.read_iff, TotalWP.letPrim_iff, TotalWP.ite_iff,
      TotalWP.assign_iff, TotalWP.ret_iff]
    refine ⟨a[lo], obs.read front, ?_⟩
    split <;> rename_i test
    · have left : a[lo] = 0 := of_decide_eq_true test
      exact ⟨(lo + 1, hi), ⟨rfl, lt, top, strip_left covered front left⟩,
        show hi - (lo + 1) < hi - lo by omega⟩
    · have left : a[lo] ≠ 0 := fun h => test (decide_eq_true h)
      refine ⟨a[hi - 1], obs.read back, ?_⟩
      split <;> rename_i test
      · have right : a[hi - 1] = 0 := of_decide_eq_true test
        exact ⟨(lo, hi - 1), ⟨rfl, show lo ≤ hi - 1 by omega, show hi - 1 ≤ a.size by omega,
          strip_right covered back right⟩, show hi - 1 - lo < hi - lo by omega⟩
      · have right : a[hi - 1] ≠ 0 := fun h => test (decide_eq_true h)
        exact ⟨rfl, minimal covered lt top left right⟩

private theorem start {xs : Buffer .nat} {h : Heap} {a : Array Nat}
    (obs : xs.Contents h a) :
    (scan xs h a obs).invariant (0, xs.length) (frame xs h (0, xs.length)) := by
  have size := obs.size_eq
  exact ⟨rfl, Nat.zero_le _, size.symm.le,
    fun i hi _ => ⟨Nat.zero_le i, by omega⟩⟩

/-- Source-level totality has no word bound or time assumption. -/
theorem width_total (a : Array Nat) :
    FunctionTotal Strip.program Strip.widthId
      (fun args h => args.head.Contents h a)
      (fun _ h k finish => finish = h ∧ MinimumWidth a k) := by
  ram_source_total_intro (xs)
  intro h obs
  change TotalWP _ Strip.widthBody _ _ _
  rw [Strip.widthBody, TotalWP.letPrim_iff, TotalWP.letPrim_iff, TotalWP.seq_iff]
  refine ((scan xs h a obs).total (start obs)).mono_post ?_ ?_
  · intro s result
    rw [TotalWP.ret_iff]
    exact result
  · exact fun _ _ result => result

private def testPrice := fragment_cost% Strip.program Guard
private def roundPrice := fragment_cost% Strip.program Body

/-- Cost of the scan including its last guard or direct return. -/
def scanCost (n : Nat) := RankedLoop.bound testPrice.val roundPrice.val n

private theorem measured {w limit cursor : Nat} (positive : 0 < w)
    {xs : Buffer .nat} {h : Heap} {a : Array Nat} (obs : xs.Contents h a)
    (fits : xs.length < 2 ^ w) (small : ∀ i (hi : i < a.size), a[i] < 2 ^ w) :
    ArenaMeasured Strip.program w limit 0 Code
      (fun finish ctrl last steps =>
        (ctrl.Satisfies (scan xs h a obs).normal (scan xs h a obs).returned finish ∧
         last = cursor) ∧ steps ≤ scanCost xs.length)
      (frame xs h (0, xs.length)) cursor := by
  have size := obs.size_eq
  refine (scan xs h a obs).measured testPrice roundPrice (start obs) ?_ ?_
  · rintro ⟨lo, hi⟩ _ ⟨rfl, le, top, _⟩ _ _ test
    change lo ≤ hi at le
    change hi ≤ a.size at top
    have lf : lo < 2 ^ w := by omega
    have hf : hi < 2 ^ w := by omega
    arena_ready
  · rintro ⟨lo, hi⟩ _ ⟨⟨rfl, _, top, _⟩, lt⟩ _ _ acted success
    change lo < hi at lt
    change hi ≤ a.size at top
    have lf : lo < 2 ^ w := by omega
    have hf : hi < 2 ^ w := by omega
    have inc : lo + 1 < 2 ^ w := by omega
    have width : hi - lo < 2 ^ w := by omega
    arena_ready
    arena_read using obs, small
    arena_ready
    arena_read using obs, small
    arena_ready

/-- The two bindings and final fallthrough return contribute their own
fixed charges. Choose the bound before any machine parameters or contents. -/
def corePrice (n : Nat) : { bound : Nat // ∀ {w limit cursor : Nat}, 0 < w →
    ∀ {xs : Buffer .nat} {h : Heap} {a : Array Nat},
    xs.Contents h a → xs.length = n → n < 2 ^ w →
    (∀ i (hi : i < a.size), a[i] < 2 ^ w) →
    ArenaReturns Strip.program w limit 0 Strip.widthBody
      ⟨Strip.width_args xs, h⟩ cursor cursor bound } := ⟨_, by
  intro w limit cursor positive xs h a obs same fits small
  have size : xs.length < 2 ^ w := same ▸ fits
  exact ArenaReturns.letPrim (Nat.two_pow_pos w)
    (ArenaReturns.letPrim size
      (ArenaReturns.seq_ret (normal := (scan xs h a obs).normal)
        (returned := (scan xs h a obs).returned) (bound := scanCost n)
        (by rw [← same]; exact measured positive obs size small)
        (fun _ _ => Nat.two_pow_pos w)))⟩

/-- Complete invocation on the represented input. The certificate includes
the outer call, both initialization instructions and the final halt. -/
def invocationPrice (n : Nat) : Nat :=
  Ram.LocalCompiler.Function.callSteps (programControl Strip.program)
    (lowerFunc Strip.program Strip.widthId) ((corePrice n).val + 2) + 1

/-- The compiler's uniform charge for one continuing round. -/
def slope : Nat := testPrice.val + roundPrice.val + 10

/-- Even at length zero the bound pays for initialization and exit.
The per-element factor is independent of the array and word width. -/
theorem invocationPrice_affine (n : Nat) :
    invocationPrice n = slope * n + invocationPrice 0 := by
  simp only [invocationPrice, Ram.LocalCompiler.Function.callSteps_eq, corePrice,
    scanCost, RankedLoop.bound, slope, Nat.mul_zero]
  omega

/-- Return the minimum covering width on the real word RAM. The execution
preserves the heap and uses no new arena storage. -/
theorem execute {w limit cursor : Nat} {xs : Buffer .nat}
    {placement : Nat → Ram.Word w} {h : Heap} {entry : Ram.Source.State w}
    {a : Array Nat} (obs : xs.Contents h a)
    (launch : FunctionArenaLaunch Strip.program Strip.widthId 0 limit placement
      (Strip.width_args xs) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Strip.program Strip.widthId 0 limit placement
        (Strip.width_args xs) h entry,
      (outcome.heap = h ∧ MinimumWidth a outcome.value) ∧ outcome.cursor = cursor ∧
      outcome.result.steps ≤ invocationPrice xs.length := by
  have fits : xs.length < 2 ^ w := launch.arguments .here
  have small : ∀ i (hi : i < a.size), a[i] < 2 ^ w :=
    fun _ hi => (launch.arena.heapRep.read (obs.read hi)).2.2
  exact ((corePrice xs.length).property launch.positive obs rfl fits small).execute
    (width_total a) launch obs

end Complexity.Language.Examples.Trim
