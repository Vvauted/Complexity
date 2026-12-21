/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.PeakCompiled
import Complexity.Language.Syntax.Induction

/-!
# Two inductions on a successful interval maximum

The source equation determines both recursive hypotheses, including the
heap between the calls. The first proof recovers the array at that heap.
The second uses it to measure the right call. A separate descent on the
interval length supplies the initial success without a resource premise.
-/

namespace Complexity.Language.Examples.Peak

open Ram.LanguageCompiler Complexity.BinarySplit

variable {xs : Buffer .nat} {lo n v : Nat} {h f : Heap} {a : Array Nat}

/-- A successful call on a legal interval preserves all aliases and
returns an attained upper bound when the interval is nonempty. -/
theorem peak_of_success (success : Divide.peak xs lo n h = Part.some (.ok v, f)) :
    xs.Contents h a → lo + n ≤ a.size → f = h ∧ IsPeak a lo n v := by
  induction success using Divide.peak.induct_eval
  case case1 xs lo n h zero _ =>
    subst n
    exact fun _ bound => ⟨rfl, IsPeak.zero bound⟩
  case case2 xs lo n h _ one value read _ =>
    subst n
    intro obs bound
    have inside : lo < a.size := bound
    have eq : value = a[lo] := Except.ok.inj (read.symm.trans (obs.read inside))
    exact ⟨rfl, eq.symm ▸ IsPeak.singleton inside⟩
  all_goals
    rename_i xs lo n h _ _ left k _ ihL right f _ ihR cmp _
    intro obs bound
    obtain ⟨kept, leftMax⟩ := ihL obs (by omega)
    obtain ⟨restored, rightMax⟩ := ihR (kept.symm ▸ obs) (by omega)
    refine ⟨restored.trans kept, ?_⟩
    have both := leftMax.append rightMax
    rw [Nat.add_sub_of_le (Nat.div_le_self n 2)] at both
  · rwa [max_eq_right cmp.le] at both
  · rwa [max_eq_left (le_of_not_gt cmp)] at both

/-- Existence needs strict descent. Only the first call's heap equality
is needed to justify the second invocation. -/
theorem peak_terminates (obs : xs.Contents h a) (bound : lo + n ≤ a.size) :
    ∃ v f, Divide.peak xs lo n h = Part.some (.ok v, f) := by
  induction n using Nat.strong_induction_on generalizing lo h with
  | h n ih =>
    rw [Divide.peak_eq]
    by_cases zero : n = 0
    · subst n
      exact ⟨0, h, by simp [source_eval]⟩
    by_cases one : n = 1
    · subst n
      have inside : lo < a.size := bound
      exact ⟨a[lo], h, by simp [source_eval, obs.read inside]⟩
    have two : 2 ≤ n := by omega
    obtain ⟨left, k, first⟩ := ih (n / 2) (half_lt two) (lo := lo) obs (by omega)
    have kept := (peak_of_success first obs (by omega)).1
    obtain ⟨right, f, second⟩ :=
      ih (n - n / 2) (sub_half_lt two) (lo := lo + n / 2) (h := k) (kept.symm ▸ obs) (by omega)
    refine ⟨if left < right then right else left, f, ?_⟩
    simp [source_eval, zero, one, show n.div 2 = n / 2 from rfl, first, second]
    split <;> rfl

/-- Recover the original source contract before choosing a word width. -/
theorem peak_total_by_induction (a : Array Nat) :
    Divide.peak_contract (fun xs lo n h => xs.Contents h a ∧ lo + n ≤ a.size)
      (fun _ lo n h v f => f = h ∧ IsPeak a lo n v) := by
  apply (Divide.peak_total_iff _ _).mpr
  rintro xs lo n h ⟨obs, bound⟩
  obtain ⟨v, f, success⟩ := peak_terminates obs bound
  exact ⟨v, f, success, peak_of_success success obs bound⟩

/-- Each measured hypothesis is paired with its exact callable contract.
The child prices add and the two calls reuse the same stack space. -/
theorem measured_of_success {w limit cursor : Nat}
    (success : Divide.peak xs lo n h = Part.some (.ok v, f))
    (width : 2 < 2 ^ w) (small : ∀ i (hi : i < a.size), a[i] < 2 ^ w) :
    xs.Contents h a → lo + n ≤ a.size → xs.length < 2 ^ w →
      Run w limit cursor xs h lo n (work toll n) := by
  induction success using Divide.peak.induct_cert
  case case1 xs lo n h zero _ =>
    subst n
    intro obs bound fits
    rw [work_zero]
    arena_measure
    case budget => ram_bound [toll]
  case case2 xs lo n h _ one value read _ =>
    subst n
    intro obs bound fits
    have size := obs.size_eq
    have inside : lo < a.size := bound
    have fit : value < 2 ^ w := by
      rw [Except.ok.inj (read.symm.trans (obs.read inside))]
      exact small lo inside
    rw [work_one]
    arena_measure using [read]
    case budget => ram_bound [toll]
  all_goals
    rename_i xs lo n h _ _ left k first ihL right f second ihR _ _
    intro obs bound fits
    have size := obs.size_eq
    have two : 2 ≤ n := by omega
    have room := depth_half two
    have rightBound : lo + n / 2 + (n - n / 2) ≤ a.size := by omega
    -- Neither the right measurement nor its domain can use the old heap.
    fail_if_success have bad := ihR obs
    fail_if_success have bad := second.post (peak_total_by_induction a) ⟨obs, rightBound⟩
    have kept : k = h := (first.post (peak_total_by_induction a)
      ⟨obs, show lo + n / 2 ≤ a.size by omega⟩).1
    have next : xs.Contents k a := kept.symm ▸ obs
    -- Both children must be measured at their respective entries.
    fail_if_success arena_measure +calls [(ihL, first.total)]
    fail_if_success arena_measure +calls [(ihR, first.total), (ihL, second.total)]
    arena_measure +calls [(ihL, first.total), (ihR, second.total)]
    case budget =>
      refine le_trans ?_ (work_half toll two)
      ram_bound [toll]

/-- The source equation, maximum, preserved heap, cursor and instruction
bound all refer to the same physical execution. -/
theorem execute_by_induction {w limit cursor : Nat}
    {placement : Nat → Ram.Word w} {entry : Ram.Source.State w}
    (obs : xs.Contents h a) (bound : lo + n ≤ a.size)
    (launch : FunctionArenaLaunch Divide.program Divide.peakId (depth n) limit placement
      (Divide.peak_args xs lo n) h cursor entry) :
    ∃ outcome : FunctionArenaExecution Divide.program Divide.peakId (depth n) limit placement
        (Divide.peak_args xs lo n) h entry,
      Divide.peak xs lo n h = Part.some (.ok outcome.value, outcome.heap) ∧
      (outcome.heap = h ∧ IsPeak a lo n outcome.value) ∧ outcome.cursor = cursor ∧
      outcome.result.steps ≤ price n := by
  obtain ⟨v, f, call, facts⟩ :=
    (peak_total_by_induction a).evidence (Divide.peak_args xs lo n) h ⟨obs, bound⟩
  ram_execute launch using (measured_of_success (a := a) call.success), call.total
    as outcome post same cost
  obtain ⟨rfl, rfl⟩ := post
  exact ⟨outcome, call.success, facts, same, cost⟩

-- An empty query succeeds even beyond the end. The legal interval
-- premise of the semantic motive cannot be obtained from success.
example (xs : Buffer .nat) (h : Heap) (a : Array Nat) :
    Divide.peak xs (a.size + 1) 0 h = Part.some (.ok 0, h) ∧
    ¬ IsPeak a (a.size + 1) 0 0 := by
  constructor
  · rw [Divide.peak_eq]
    simp [source_eval]
  · intro peak
    exact Nat.not_succ_le_self _ peak.inBounds

-- A singleton cannot return an arbitrary upper bound.
example (obs : xs.Contents h a) (inside : lo < a.size) (wrong : v ≠ a[lo]) :
    Divide.peak xs lo 1 h ≠ Part.some (.ok v, f) := by
  intro success
  obtain ⟨i, low, high, eq⟩ :=
    (peak_of_success success obs inside).2.attained Nat.zero_lt_one
  have : i = lo := by omega
  subst i
  exact wrong eq

-- On three cells the right subtree has two cells. Its work and stack
-- requirements cannot be replaced by the smaller left subtree's.
example : ¬ (work toll 1 + work toll 2 + toll ≤ work toll 1 + toll) ∧
    ¬ (max (depth 1) (depth 2) + 1 ≤ depth 1 + 1) := by
  rw [depth_one, depth_eq_log2 (by decide : 2 ≤ 2), work_one,
    work_eq_of_pos toll (by decide : 0 < 2)]
  have positive : 1 ≤ toll := by ram_bound [toll]
  omega

end Complexity.Language.Examples.Peak
