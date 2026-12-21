/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Syntax.Induction
import Complexity.Language.Heap.Restriction

/-!
# Successful calls across loop and scope exits

The scratch calculation retains a borrowed handle across both exits. The
recursive calculation needs the hypothesis for a call inside a loop body.
Both arguments start with one successful observation of the source action.
-/

namespace Complexity.Language.Examples.ControlInduction

source_program ControlFlow where
  def choose (xs : Buffer Nat) (n : Nat) : Nat := do
    with_scratch do
      let temp ← Buffer.alloc 1 n
      if 0 < n then
        let first ← temp.get 0
        return first
    return 0

  def depth (n : Nat) : Nat := do
    while 0 < n do
      let child ← depth (n - 1)
      return child + 1
    return 0

variable {xs : Buffer .nat} {n v : Nat} {h f : Heap}

/-- The caller's handle must be rooted even if the scope never dereferences it.
Both exits discard the temporary cell. -/
theorem choose_of_success (success : ControlFlow.choose xs n h = Part.some (.ok v, f)) :
    xs.Rooted h ∧ v = n ∧ f = h := by
  induction success using ControlFlow.choose.induct_eval
  case case1 xs n h temp fresh allocated _ first loaded safe _ =>
    refine ⟨safe.1 .here, ?_, ?_⟩
    · have read := h.read_alloc (τ := .nat) n (show 0 < 1 by decide)
      rw [allocated] at read
      exact Except.ok.inj (loaded.symm.trans read)
    · simpa only [allocated] using h.take_alloc_self (τ := .nat) 1 n
  case case2 xs n h temp fresh allocated zero safe _ =>
    refine ⟨safe.1 .here, (Nat.eq_zero_of_not_pos zero).symm, ?_⟩
    simpa only [allocated] using h.take_alloc_self (τ := .nat) 1 n

/-- A true guard returns from the first body, using the actual child result.
The trailing return is reached only on a false guard. -/
theorem depth_of_success (success : ControlFlow.depth n h = Part.some (.ok v, f)) :
    v = n ∧ f = h := by
  induction success using ControlFlow.depth.induct_eval
  case case1 n h finish run reached _ =>
    cases run with
    | whileFalse test =>
      have path : PathEvidence _ _ _ (fun _ => False)
          (fun value state => value = false ∧ state = finish) _ :=
        ⟨⟨_, _, test, rfl, rfl⟩, (reached _ .refl).1⟩
      obtain ⟨zero, rfl⟩ := path.letPrim.ret
      change decide (0 < n) = false at zero
      exact ⟨(Nat.eq_zero_of_not_pos (of_decide_eq_false zero)).symm, rfl⟩
    | whileTrue test iteration _ =>
      have path : PathEvidence _ _ _ (fun _ => True) (fun _ _ => False) _ :=
        ⟨⟨_, _, iteration, trivial⟩, (reached _ .refl).2 _ test⟩
      obtain ⟨_, _, _, _, rest⟩ := path.letPrim.call
      exact False.elim rest.letPrim.ret
  case case2 n h value finish run reached _ =>
    cases run with
    | whileTrue test iteration _ =>
      have path : PathEvidence _ _ _ (fun _ => True) (fun _ _ => False) _ :=
        ⟨⟨_, _, iteration, trivial⟩, (reached _ .refl).2 _ test⟩
      obtain ⟨_, _, _, _, rest⟩ := path.letPrim.call
      exact False.elim rest.letPrim.ret
    | whileReturn test iteration =>
      have check : PathEvidence _ _ _ (fun _ => False)
          (fun value state => value = true ∧ state = _) _ :=
        ⟨⟨_, _, test, rfl, rfl⟩, (reached _ .refl).1⟩
      obtain ⟨positive, rfl⟩ := check.letPrim.ret
      change decide (0 < n) = true at positive
      have path : PathEvidence _ _ _ (fun _ => False)
          (fun v state => v = value ∧ state = finish) _ :=
        ⟨⟨_, _, iteration, rfl, rfl⟩, (reached _ .refl).2 _ test⟩
      obtain ⟨child, after, call, ih, rest⟩ := path.letPrim.call
      obtain ⟨rfl, rfl⟩ := rest.letPrim.ret
      have childPost : child = n - 1 ∧ after = h := ih rfl call
      change Nat.add child 1 = n ∧ after = h
      rw [childPost.1]
      exact ⟨Nat.sub_add_cancel (of_decide_eq_true positive), childPost.2⟩

end Complexity.Language.Examples.ControlInduction
