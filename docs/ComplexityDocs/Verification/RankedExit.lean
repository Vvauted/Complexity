/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep

/-!
# Returning at rank zero

[Loop proofs](ComplexityDocs/Verification/Loops.html) ·
[Fragment costs](ComplexityDocs/Verification/FragmentCost.html)

Euclid's algorithm keeps two natural numbers `a` and `b`. Its guard
always succeeds. If `a = 0`, the body returns `b` immediately. Otherwise
it replaces the pair by `(b % a, a)`. The first coordinate bounds the
number of times the loop can **continue**. There is still a guard and a
returning body to execute when that coordinate reaches zero.

The `RankedLoop` certificate records the transition once.
`RankedLoop.total` proves termination and the returned gcd for all
inputs. `RankedLoop.measured` uses that same certificate to bound
the steps of the loop when the inputs fit.

## One source argument

We use typed statements directly. Inside the update the four locals,
from innermost to outermost, are the remainder, the zero test, `a` and
`b`. Saving the remainder first lets the two assignments share the
original operands.
-/

namespace ComplexityDocs.Verification.RankedExit

open Complexity.Language

private def program : Program [] := ⟨fun fn => Fin.elim0 fn⟩

private def always : Stmt [] [.nat, .nat] .bool := .ret (.bool true)

private def step : Stmt [] [.nat, .nat] .nat :=
  .letPrim (.eq (.var .here) (.nat 0))
    (.ite (.var .here)
      (.ret (.var (.there (.there .here))))
      (.letPrim (.mod (.var (.there (.there .here))) (.var (.there .here)))
        (.seq
          (.assign (.there (.there (.there .here))) (.atom (.var (.there (.there .here)))))
          (.assign (.there (.there .here)) (.atom (.var .here))))))

private def pair (a b : Nat) (heap : Heap) : State [.nat, .nat] :=
  ⟨Env.cons a (Env.cons b Env.empty), heap⟩

private def represents (x y : Nat) (heap : Heap) (i : Nat × Nat)
    (s : State [.nat, .nat]) : Prop :=
  s = pair i.1 i.2 heap ∧ i.1 ≤ max x y ∧ i.2 ≤ max x y ∧ Nat.gcd i.1 i.2 = Nat.gcd x y

private def euclid (x y : Nat) (heap : Heap) : RankedLoop program always step (Nat × Nat) where
  invariant := represents x y heap
  active := represents x y heap
  rank := Prod.fst
  normal := fun _ => False
  returned := fun value after => value = Nat.gcd x y ∧ after = pair 0 value heap
  test := by
    intro i s valid
    exact (TotalWP.ret_iff _).mpr valid
  advance := by
    rintro ⟨a, b⟩ _ ⟨rfl, small, _, same⟩
    rw [step, TotalWP.letPrim_iff, TotalWP.ite_iff]
    change if decide (a = 0) then _ else _
    simp only [decide_eq_true_eq]
    split
    · subst a
      rw [TotalWP.ret_iff]
      exact ⟨(Nat.gcd_zero_left b).symm.trans same, rfl⟩
    · rename_i nonzero
      rw [TotalWP.letPrim_iff, TotalWP.seq_iff, TotalWP.assign_iff, TotalWP.assign_iff]
      have smaller := Nat.mod_lt b (Nat.pos_of_ne_zero nonzero)
      exact ⟨(b % a, a), ⟨rfl, smaller.le.trans small, small, (Nat.gcd_rec a b).symm.trans same⟩,
        smaller⟩

private theorem initial (x y : Nat) (heap : Heap) :
    (euclid x y heap).invariant (x, y) (pair x y heap) :=
  ⟨rfl, Nat.le_max_left _ _, Nat.le_max_right _ _, rfl⟩

example (x y : Nat) (heap : Heap) :
    TotalWP program (.while always step) (fun _ => False)
      (fun value after => value = Nat.gcd x y ∧ after = pair 0 value heap) (pair x y heap) :=
  (euclid x y heap).total (initial x y heap)

/-!
## Why a return is allowed

At `(0, y)` the guard returns true and the body takes the return branch.
`Exec.whileReturn` has no recursive execution premise. Replacing the body
by `skip` would leave the same state ready for another iteration forever.
The second check rules out every choice of index and rank for that
loop with a represented entry.
-/

example (y : Nat) (heap : Heap) :
    Exec program (.while always step) (pair 0 y heap) (pair 0 y heap) (.returned y) :=
  .whileReturn (.ret _ _) (.letPrim (.iteTrue rfl (.ret _ _)))

example {Index : Type _} (p : RankedLoop program always (.skip (result := .nat)) Index)
    (i : Index) (s : State [.nat, .nat]) : ¬ p.invariant i s := by
  induction i using (measure p.rank).wf.induction with
  | h i ih =>
    intro valid
    have active : p.active i s := (TotalWP.ret_iff _).mp (p.test i s valid)
    obtain ⟨j, next, smaller⟩ := TotalWP.skip_iff.mp (p.advance i s active)
    exact ih j smaller next

/-!
## Measuring the same loop

`fragment_cost%` supplies uniform prices for the two statements. The
source invariant already bounds both operands by the larger input.
A positive width represents the true guard, and the remainder fits
because it is at most the dividend. The two assignments use the same
arena cursor. The proof reuses the gcd identity and descent through
the certificate.

`arena_ready` follows the zero test, the remainder binding and both
assignments. Only the remainder bound needs a mathematical argument.
-/

open Ram.LanguageCompiler

private def testCost := fragment_cost% program always
private def stepCost := fragment_cost% program step

private theorem measured (x y : Nat) (heap : Heap) (w limit depth cursor : Nat)
    (positive : 0 < w) (fits : max x y < 2 ^ w) :
    ArenaMeasured program w limit depth (.while always step)
      (fun finish ctrl last steps =>
        ctrl = .returned (Nat.gcd x y) ∧ finish = pair 0 (Nat.gcd x y) heap ∧
        last = cursor ∧ steps ≤ RankedLoop.bound testCost.val stepCost.val x)
      (pair x y heap) cursor := by
  refine ArenaMeasured.mono_post
    ((euclid x y heap).measured testCost stepCost (initial x y heap) ?_ ?_) ?_
  · intro i s valid after again tested
    arena_ready
  · rintro ⟨a, b⟩ _ ⟨rfl, left, right, _⟩ _ _ acted _
    have ha : a < 2 ^ w := lt_of_le_of_lt left fits
    have hb : b < 2 ^ w := lt_of_le_of_lt right fits
    have rem : b % a < 2 ^ w := lt_of_le_of_lt (Nat.mod_le b a) hb
    arena_ready
  · rintro finish ctrl last steps ⟨⟨outcome, rfl⟩, paid⟩
    cases ctrl with
    | normal | fault _ => exact False.elim outcome
    | returned value =>
      obtain ⟨rfl, rfl⟩ := outcome
      exact ⟨rfl, rfl, rfl, paid⟩

/-!
At zero the continuation term vanishes. The remaining bound covers
both fragments and the compiler's direct-return overhead. This is a
loop bound. A whole invocation would also need launch and placement
evidence.
-/

example (y : Nat) (heap : Heap) (w limit depth cursor : Nat)
    (positive : 0 < w) (fits : y < 2 ^ w) :
    ArenaMeasured program w limit depth (.while always step)
      (fun finish ctrl last steps =>
        ctrl = .returned y ∧ finish = pair 0 y heap ∧ last = cursor ∧
        steps ≤ testCost.val + stepCost.val + 17) (pair 0 y heap) cursor := by
  simpa only [Nat.gcd_zero_left, RankedLoop.bound, Nat.mul_zero, Nat.zero_add] using
    measured 0 y heap w limit depth cursor positive (by simpa using fits)

/-!
Even when both inputs are zero, a zero-bit word cannot represent
the true guard. No measurement is possible at that width, even with
an unrestricted postcondition.
-/

example (heap : Heap) (limit depth cursor : Nat) :
    ¬ ArenaMeasured program 0 limit depth (.while always step)
      (fun _ _ _ _ => True) (pair 0 0 heap) cursor := by
  rintro ⟨_, _, _, _, _, ready, _⟩
  cases ready with
  | whileFalse test => cases test
  | whileTrue test _ _ | whileReturn test _ =>
    cases test with
    | ret _ _ fits => exact Nat.lt_irrefl 1 fits

end ComplexityDocs.Verification.RankedExit
