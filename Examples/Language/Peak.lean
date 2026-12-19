/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Eval.Simp

/-!
# Maximum of a borrowed buffer interval

Both recursive calls use the same buffer. The first call preserves the
entire heap, so the second call can read the original array at its new
offset. Termination follows from the lengths of the two subintervals.
-/

namespace Complexity.Language.Examples.Peak

source_program Divide where
  def peak (xs : Buffer Nat) (lo : Nat) (n : Nat) : Nat := do
    if n == 0 then
      return 0
    else
      if n == 1 then
        let value ← xs.get lo
        return value
      else
        let half := n / 2
        let mid := lo + half
        let rest := n - half
        let left ← peak xs lo half
        let right ← peak xs mid rest
        if left < right then
          return right
        else
          return left

/-- The maximum on `[lo, lo + n)` is zero for an empty interval and is
attained by a cell of the interval otherwise. -/
structure IsPeak (a : Array Nat) (lo n value : Nat) : Prop where
  inBounds : lo + n ≤ a.size
  upper : ∀ i, lo ≤ i → ∀ hi : i < lo + n, a[i]'(hi.trans_le inBounds) ≤ value
  empty : n = 0 → value = 0
  attained : 0 < n → ∃ i, lo ≤ i ∧ ∃ hi : i < lo + n, value = a[i]'(hi.trans_le inBounds)

/-- An empty interval may start at the end of the buffer. -/
theorem IsPeak.zero {a : Array Nat} {lo : Nat} (bound : lo ≤ a.size) :
    IsPeak a lo 0 0 :=
  ⟨bound, fun _ low high => False.elim (Nat.not_lt_of_le low high), fun _ => rfl, by omega⟩

/-- A singleton interval attains its maximum at its only index. -/
theorem IsPeak.singleton {a : Array Nat} {lo : Nat} (inside : lo < a.size) :
    IsPeak a lo 1 a[lo] := by
  refine ⟨inside, ?_, by omega, fun _ => ⟨lo, le_rfl, Nat.lt_succ_self _, rfl⟩⟩
  intro i low high
  have : i = lo := by omega
  subst i
  exact le_rfl

/-- Combine maxima of adjacent intervals, allowing either one to be empty. -/
theorem IsPeak.append {a : Array Nat} {lo m n left right : Nat}
    (first : IsPeak a lo m left) (second : IsPeak a (lo + m) n right) :
    IsPeak a lo (m + n) (max left right) := by
  by_cases hm : m = 0
  · subst m
    simpa [first.empty rfl] using second
  by_cases hn : n = 0
  · subst n
    simpa [second.empty rfl] using first
  refine ⟨by simpa only [Nat.add_assoc] using second.inBounds, ?_, by omega, ?_⟩
  · intro i low high
    by_cases before : i < lo + m
    · exact (first.upper i low before).trans (le_max_left _ _)
    · exact (second.upper i (by omega) (by omega)).trans (le_max_right _ _)
  · intro _
    rcases le_total left right with le | le
    · obtain ⟨i, low, high, hit⟩ := second.attained (by omega)
      exact ⟨i, by omega, by omega, (max_eq_right le).trans hit⟩
    · obtain ⟨i, low, high, hit⟩ := first.attained (by omega)
      exact ⟨i, low, by omega, (max_eq_left le).trans hit⟩

/-- Every legal interval terminates with its maximum and preserves the
initial heap, including all aliases of the borrowed buffer. -/
theorem peak_total (a : Array Nat) :
    FunctionTotal Divide.program Divide.peakId
      (fun args heap => args.head.Contents heap a ∧ args.tail.head + args.tail.tail.head ≤ a.size)
      (fun args h value after => after = h ∧ IsPeak a args.tail.head args.tail.tail.head value) := by
  apply (Divide.peak_total_iff
    (fun xs lo n h => xs.Contents h a ∧ lo + n ≤ a.size)
    (fun _ lo n h value after => after = h ∧ IsPeak a lo n value)).mpr
  rintro xs lo n h ⟨obs, bound⟩
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    rw [Divide.peak_eq]
    by_cases zero : n = 0
    · subst n
      exact ⟨0, h, by simp [source_eval], rfl, IsPeak.zero bound⟩
    by_cases one : n = 1
    · subst n
      have inside : lo < a.size := bound
      exact ⟨a[lo], h, by simp [source_eval, obs.read inside], rfl, IsPeak.singleton inside⟩
    obtain ⟨left, middle, first, kept, leftMax⟩ := ih (n / 2) (by omega) lo (by omega)
    subst middle
    obtain ⟨right, finish, second, kept, rightMax⟩ :=
      ih (n - n / 2) (by omega) (lo + n / 2) (by omega)
    subst finish
    refine ⟨max left right, h, ?_, rfl, ?_⟩
    · simp [source_eval, zero, one, show n.div 2 = n / 2 from rfl, first, second]
      split <;> rename_i lt
      · rw [max_eq_right lt.le]
        rfl
      · rw [max_eq_left (le_of_not_gt lt)]
        rfl
    · simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using leftMax.append rightMax

end Complexity.Language.Examples.Peak
