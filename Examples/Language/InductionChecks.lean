/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Syntax.Induction
import Complexity.Computability.Ram.Compiler.Language.Encoding

/-!
# Native source induction checks

The helper and the recursive caller have identical signatures. Only the
self call supplies an induction hypothesis, starting in the heap returned
by the helper. The zero branch returns before either call.
-/

namespace Complexity.Language.Examples.InductionChecks

source_program Actions where
  def mark (xs : Buffer Nat) (n : Nat) : Nat := do
    xs.set 0 n
    return n

  def run (xs : Buffer Nat) (n : Nat) : Nat := do
    if n == 0 then
      return 0
    let m ← mark xs n
    let k ← run xs (m - 1)
    return k + 1

  def spin : Nat := do
    let r ← spin
    return r

  def unused (n : Nat) : Nat := do
    return n

source_program (pure) Pure where
  def inc (n : Nat) : Nat := do
    if n == 0 then
      return 1
    else
      let k ← inc (n - 1)
      return k + 1
    termination_by n
    decreasing_by simp_wf; simp_all +zetaDelta; omega

open Actions Ram.LanguageCompiler

variable {xs : Buffer .nat} {n v : Nat} {h f : Heap}

/-- Recover the actual write once, for use at each helper call. -/
theorem mark_write (ok : mark xs n h = Part.some (.ok v, f)) :
    v = n ∧ h.write xs 0 n = .ok f := by
  induction ok using Actions.mark.induct_eval with
  | case1 xs n h f written _ => exact ⟨rfl, written⟩

/-- A nonempty countdown leaves its last mark visible through the same handle. -/
theorem run_result (ok : run xs n h = Part.some (.ok v, f)) :
    v = n ∧ (n = 0 → f = h) ∧ (n ≠ 0 → f.read xs 0 = .ok 1) := by
  induction ok using run.induct_eval with
  | case1 xs n h zero early =>
    guard_hyp early : run xs n h = Part.some (.ok 0, h)
    exact ⟨zero.symm, fun _ => rfl, fun hn => False.elim (hn zero)⟩
  | case2 xs n h pos m mid helper k f child ih _ =>
    guard_hyp helper : mark xs n h = Part.some (.ok m, mid)
    guard_hyp child : run xs (m - 1) mid = Part.some (.ok k, f)
    -- Reject the child equation at the old heap and an IH for the helper.
    fail_if_success have stale : run xs (m - 1) h = Part.some (.ok k, f) := child
    fail_if_success
      have extra : m = n ∧ (n = 0 → mid = h) ∧ (n ≠ 0 → mid.read xs 0 = .ok 1) := by
        assumption
    obtain ⟨rfl, written⟩ := mark_write helper
    obtain ⟨count, same, last⟩ := ih
    refine ⟨by omega, fun zero => False.elim (pos zero), fun _ => ?_⟩
    by_cases done : m - 1 = 0
    · rw [same done]
      have one : m = 1 := by omega
      subst m
      exact Heap.read_write written
    exact last done

/-- Omitting the helper would lose the index obligation on every positive input. -/
theorem empty_iff (empty : xs.length = 0) :
    (∃ v f, run xs n h = Part.some (.ok v, f)) ↔ n = 0 := by
  constructor
  · rintro ⟨v, f, ok⟩
    induction ok using Actions.run.induct_eval with
    | case1 _ _ _ zero _ => exact zero
    | case2 _ _ _ _ _ _ helper _ _ _ _ _ =>
      obtain ⟨_, _, _, bound, _⟩ := Heap.write_eq_ok_iff.mp (mark_write helper).2
      omega
  · rintro rfl
    exact ⟨0, h, by rw [run_eq]; simp [source_eval]⟩

/-- The zero-argument action has an eliminator but no successful invocation. -/
theorem spin_no_success (h : Heap) :
    ¬ ∃ v f, Actions.spin h = Part.some (.ok v, f) := by
  rintro ⟨v, f, ok⟩
  induction ok using Actions.spin.induct_eval with
  | case1 _ _ _ _ ih _ => exact ih

/-- The public name eliminates success of the pure function's source action. -/
theorem inc_result (ok : Pure.inc_action n h = Part.some (.ok v, f)) :
    v = n + 1 ∧ f = h := by
  induction ok using Pure.inc.induct_eval with
  | case1 n h zero _ => exact ⟨by omega, rfl⟩
  | case2 n h pos k f _ ih _ => exact ⟨by omega, ih.2⟩

/-- Lean's own functional induction remains available on the mathematical model. -/
theorem inc_model (n : Nat) : Pure.inc n = n + 1 := by
  induction n using Pure.inc.induct with
  | case1 n ih =>
    rw [Pure.inc]
    by_cases zero : n = 0
    · simp [zero, Id.run, Id.instMonad]
    have recEq : Pure.inc (n - 1) = n - 1 + 1 := ih (by simp [zero])
    simp [Id.run, Id.instMonad, zero, recEq]
    omega

/-- A one-bit argument can give a successful result outside the same width. -/
theorem inc_overflow (h : Heap) :
    ValueFits 1 (τ := .nat) 1 ∧ Pure.inc_action 1 h = Part.some (.ok 2, h) ∧
      ¬ ValueFits 1 (τ := .nat) 2 := by
  refine ⟨by simp [ValueFits], ?_, by simp [ValueFits]⟩
  have base : Pure.inc_action 0 h = Part.some (.ok 1, h) := by
    rw [Pure.inc_action_eq]
    simp [source_eval]
  rw [Pure.inc_action_eq]
  simp [source_eval, base]

-- Ordinary name resolution finds the candidate without demanding its proof.
run_cmd do
  let name := `Complexity.Language.Examples.InductionChecks.Actions.unused.induct_eval
  let found ← Lean.resolveGlobalConstNoOverload (Lean.mkIdent `Actions.unused.induct_eval)
  unless found == name do
    throwError "unexpected induction name {found}"
  if (← Lean.getEnv).contains name then
    throwError "unused induction rule was generated eagerly"

end Complexity.Language.Examples.InductionChecks
