/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Syntax.Induction
import Complexity.Language.Verification.LoopInduction
import Complexity.Language.Eval.Pointwise

/-!
# Recursive calls on successive loop heads

The loop computes a bounded count. Every round obtains its counter from
a recursive call on the current index. Reaching the cap returns from the
body. Reaching the input length falls through to the trailing return.
The same preservation proof covers the normal rounds before either exit.
-/

namespace Complexity.Language.Examples.IterationInduction

source_program Saturate where
  def clip (n : Nat) (cap : Nat) : Nat := do
    let mut i := 0
    while i < n do
      let child ← clip i cap
      if child == cap then
        return child
      else
        i := child + 1
    return i

open Saturate.clip_loop1

variable {n cap v : Nat} {h f : Heap}

private def headState (n cap : Nat) (h : Heap) (i : Nat) : State [.nat, .nat, .nat] :=
  State.cons i ⟨Saturate.clip_args n cap, h⟩

private def Bounded (n cap : Nat) (h : Heap) (s : State [.nat, .nat, .nat]) : Prop :=
  ∃ i, i ≤ n ∧ i ≤ cap ∧ s = headState n cap h i

private theorem start (n cap : Nat) (h : Heap) :
    Bounded n cap h (headState n cap h 0) :=
  ⟨0, Nat.zero_le _, Nat.zero_le _, rfl⟩

/-- The current index and heap are recovered at the last guard on either exit.
The returning body supplies its own recursive hypothesis at that index. -/
theorem clip_of_success (success : Saturate.clip n cap h = Part.some (.ok v, f)) :
    v = min n cap ∧ f = h := by
  induction success using Saturate.clip.induct_eval
  case' case1 n cap h finish run reached _ | case2 n cap h value finish run reached _ =>
    have exit := run.loop_invariant reached (start n cap h) (by
      rintro _ check next ⟨i, _, le, rfl⟩ test body
      -- Only the guard path identifies the body entry with the head here.
      fail_if_success
        have stale : PathEvidence _ _ _ _ _ (headState n cap h i) := body
      obtain ⟨lt, rfl⟩ := test.letPrim.ret
      have active : i < n := of_decide_eq_true lt
      obtain ⟨child, after, call, ih, rest⟩ := body.call
      fail_if_success
        have wrong : Saturate.clip (i + 1) cap h = Part.some (.ok child, after) := call
      fail_if_success have missing : child = min i cap ∧ after = h := ih rfl
      have result : child = min i cap ∧ after = h := ih rfl call
      rw [min_eq_left le] at result
      obtain ⟨same, kept⟩ := result
      subst child after
      rcases rest.letPrim.branch with ⟨_, stop⟩ | ⟨below, increment⟩
      · exact False.elim stop.ret
      · have ne : i ≠ cap := beq_eq_false_iff_ne.mp below
        exact ⟨i + 1, active, by omega, increment.assign.symm⟩)
  case case1 =>
    obtain ⟨_, ⟨i, bound, le, rfl⟩, test⟩ := exit
    obtain ⟨done, rfl⟩ := test.letPrim.ret
    have stopped : ¬ i < n := of_decide_eq_false done
    change i = min n cap ∧ h = h
    exact ⟨by omega, rfl⟩
  case case2 =>
    obtain ⟨_, check, valid, test, body⟩ := exit
    -- A returning body cannot supply the next normal head.
    fail_if_success
      have wrong : PathEvidence _ _ _ (fun s => s = finish) (fun _ _ => False) check := body
    obtain ⟨i, _, le, rfl⟩ := valid
    obtain ⟨lt, rfl⟩ := test.letPrim.ret
    have active : i < n := of_decide_eq_true lt
    obtain ⟨child, after, call, ih, rest⟩ := body.call
    have result : child = min i cap ∧ after = h := ih rfl call
    rw [min_eq_left le] at result
    obtain ⟨same, kept⟩ := result
    subst child after
    rcases rest.letPrim.branch with ⟨hit, stop⟩ | ⟨_, increment⟩
    · have eq : i = cap := beq_iff_eq.mp hit
      obtain ⟨rfl, rfl⟩ := stop.ret
      change i = min n cap ∧ h = h
      exact ⟨by omega, rfl⟩
    · exact False.elim increment.assign

/-- Existence requires two independent decreases. Every child has a smaller
input, and every continuing round has fewer remaining indices. -/
theorem clip_eval (n cap : Nat) (h : Heap) :
    Saturate.clip n cap h = Part.some (.ok (min n cap), h) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices total : TotalWP Saturate.program Saturate.clipBody (fun _ => False)
        (fun _ _ => True) ⟨Saturate.clip_args n cap, h⟩ by
      obtain ⟨finish, control, run, post⟩ := total
      cases control with
      | normal | fault _ => exact False.elim post
      | returned v =>
        have success : Saturate.clip n cap h = Part.some (.ok v, finish.heap) :=
          Program.eval_eq_ok_iff.mpr ⟨finish, run, rfl⟩
        obtain ⟨value, kept⟩ := clip_of_success success
        rwa [value, kept] at success
    rw [Saturate.clipBody, TotalWP.letPrim_iff, TotalWP.seq_iff]
    refine TotalWP.while_variant (invariant := Bounded n cap h)
      (fun s => n - s.locals.head) ?_ (start n cap h)
    rintro _ ⟨i, _, le, rfl⟩
    rw [Guard, TotalWP.letPrim_iff, TotalWP.ret_iff]
    split
    · rename_i active
      have lt : i < n := of_decide_eq_true active
      have child := ih i lt
      rw [min_eq_left le] at child
      refine TotalWP.call (FunctionTotal.of_eval_at (program := Saturate.program)
        (fn := Saturate.clipId) (args := Saturate.clip_args i cap) (heap := h)
        (value := i) (finish := h) child) ⟨rfl, rfl⟩ ?_
      rintro x k ⟨eq, kept⟩
      subst x k
      rw [TotalWP.letPrim_iff, TotalWP.ite_iff]
      split
      · exact (TotalWP.ret_iff _).mpr trivial
      · rename_i below
        have ne : i ≠ cap := fun eq => below (beq_iff_eq.mpr eq)
        apply TotalWP.assign
        exact ⟨⟨i + 1, lt, by omega, rfl⟩, show n - (i + 1) < n - i by omega⟩
    · exact (TotalWP.ret_iff _).mpr trivial

-- Two normal rounds precede the false guard or the returning third body.
example (h : Heap) :
    Saturate.clip 2 2 h = Part.some (.ok 2, h) ∧
    Saturate.clip 3 2 h = Part.some (.ok 2, h) :=
  ⟨clip_eval 2 2 h, clip_eval 3 2 h⟩

-- The first two positive indices give different child observations.
example (h : Heap) : Saturate.clip 1 2 h ≠ Saturate.clip 2 2 h := by
  rw [clip_eval, clip_eval]
  intro eq
  have bad : (1 : Nat) = 2 := Except.ok.inj (congrArg Prod.fst (Part.some_inj.mp eq))
  contradiction

end Complexity.Language.Examples.IterationInduction
