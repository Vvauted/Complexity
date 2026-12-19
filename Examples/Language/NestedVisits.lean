/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ParsedResources
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Locals
import Complexity.Computability.Ram.Compiler.Language.Program.ScalarFootprint
import Complexity.Computability.Ram.Compiler.Language.LocalsTactic

/-!
# Counting pairs with a variable inner budget

The loop for index `i` performs exactly `i` visits. Its final guard also
runs when `i = 0`. We first prove the mathematical result without any cost
assumptions. The measured proof uses the same partial sum to bound the
counter at every update.
-/

namespace Complexity.Examples.Triangle
open Language Program Ram.LanguageCompiler

source_program Pairs where
  def count (n : Nat) : Nat := do
    let mut total := 0
    for i in [:n] do
      for _ in [:i] do
        total := total + 1
    return total

/-- The compiled entry for the two nested ranges. -/
def count : Complexity.Program Nat Nat := program% Pairs.count

/-- Number of pairs with second coordinate below the first. -/
def visits (n : Nat) := ∑ i ∈ Finset.range n, i

private theorem visits_succ (i : Nat) : visits (i + 1) = visits i + i :=
  Finset.sum_range_succ _ _

private theorem visits_le {i n : Nat} (le : i ≤ n) : visits i ≤ n ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range i, n :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_range.mp hi).le.trans le
    _ = i * n := by simp
    _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ le

private theorem count_eq (n : Nat) : Pairs.count_model n = visits n := by
  have fold (xs : List Nat) (a : Nat) :
      xs.foldl (fun acc _ => acc + 1) a = a + xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons i xs ih => rw [List.foldl_cons, ih, List.length_cons]; omega
  change (List.range' 0 ((n - 0 + 1 - 1) / 1)).foldl (fun a i =>
    (List.range' 0 ((i - 0 + 1 - 1) / 1)).foldl (fun acc _ => acc + 1) a) 0 = visits n
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, fold,
    List.length_range, ← List.range_eq_range']
  induction n with
  | zero => simp [visits]
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, visits_succ]; rfl

/-- The result counts pairs, including when either range is empty. -/
theorem correct : count.CorrectParsed some some (fun _ => True) (fun n r => r = visits n) := by
  have raw : count.Correct (fun _ => True) (fun n r => r = visits n) := by
    program_correct Pairs.count using count_eq
  intro rawInput input parsed _
  cases Option.some.inj parsed
  obtain ⟨result, returned, same⟩ := raw rawInput trivial
  exact ⟨result, result, returned, rfl, same⟩

open StmtCostBound

section Inner
open Pairs.count_loop2

private def testCost := fragment_cost% Pairs.program Guard
private def workCost := fragment_cost% Pairs.program Body

private def innerAt (n i j : Nat) : Locals :=
  (j, i, i, i, visits i + j, n, ())

private theorem inner {w n i : Nat} (heap : Heap) (fits : n < 2 ^ w)
    (sqFits : n ^ 2 < 2 ^ w) (hi : i < n) :
    ArenaMeasured Pairs.program w 1 0 Code
      (fun finish control c steps =>
        (control = .normal ∧ View finish.locals = innerAt n i i ∧ c = 1) ∧
        steps ≤ whileSumBound (fun _ => testCost.val) (fun _ => workCost.val) 0 i)
      ⟨View.symm (innerAt n i 0), heap⟩ 1 := by
  have fit := (visits_le hi).trans_lt sqFits
  rw [visits_succ] at fit
  refine ArenaMeasured.while_count_locals View i (innerAt n i)
    (fun _ => testCost.val) (fun _ => workCost.val) ?_ ?_ (Nat.zero_le i)
  · intro j h _ within
    refine testCost.with_bound ?_
    unfold innerAt
    ram_source_locals Pairs.count_loop2
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega | split <;> omega
  · intro j h _ active
    refine workCost.with_bound ?_
    unfold innerAt
    ram_source_locals Pairs.count_loop2
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega | rw [Nat.add_assoc]

end Inner

open Pairs.count_loop1

private def outerGuard := fragment_cost% Pairs.program Guard
private def price (i : Nat) := whileLinearBound testCost.val workCost.val i + 100
private def outerAt (n i : Nat) : Locals := (i, visits i, n, ())

private theorem outer {w n : Nat} (heap : Heap) (fits : n < 2 ^ w)
    (sqFits : n ^ 2 < 2 ^ w) :
    ArenaMeasured Pairs.program w 1 0 Code
      (fun finish control c steps =>
        (control = .normal ∧ View finish.locals = outerAt n n ∧ c = 1) ∧
        steps ≤ whileSumBound (fun _ => outerGuard.val) price 0 n)
      ⟨View.symm (outerAt n 0), heap⟩ 1 := by
  refine ArenaMeasured.while_count_locals View n (outerAt n)
    (fun _ => outerGuard.val) price ?_ ?_ (Nat.zero_le n)
  · intro i h _ within
    refine outerGuard.with_bound ?_
    unfold outerAt
    ram_source_locals Pairs.count_loop1
    ram_source_arena_step
    all_goals first | exact ⟨rfl, rfl⟩ | omega | split <;> omega
  · intro i h _ active
    unfold outerAt
    ram_source_locals Pairs.count_loop1
    ram_source_arena_step
    all_goals try omega
    refine (inner h fits sqFits active).continue_locals ?_
    intro finalHeap steps paid
    rw [whileSumBound_const, Nat.sub_zero] at paid
    unfold innerAt
    ram_source_locals Pairs.count_loop2
    ram_source_arena_step
    all_goals first | omega | (simp [visits_succ, price, primCodeSize, fieldCount]; omega)

private def budget (n : Nat) :=
  whileSumBound (fun _ => outerGuard.val) price 0 n + 100

private theorem measured : count.FootprintBound 0 1 budget (fun _ => 1) := by
  apply FootprintBound.of_nat
  intro n w admitted fits
  change ArenaMeasured Pairs.program w 1 0 Pairs.countBody _ ⟨Pairs.count_args n, _⟩ 1
  ram_source_arena_step
  refine (outer (Input.heap n) fits (nat_sq_lt_word admitted)).continue_locals ?_
  intro finalHeap steps paid
  unfold outerAt
  ram_source_locals Pairs.count_loop1
  ram_source_arena_step
  · exact (visits_le (le_refl n)).trans_lt (nat_sq_lt_word admitted)
  · simp only [budget, primCodeSize, fieldCount]
    omega

private def rate := testCost.val + workCost.val + 10 +
  (outerGuard.val + (testCost.val + 11 + 100) + 10)
private def base := outerGuard.val + 11 + 100

private theorem budget_le (n : Nat) : budget n ≤ rate * n ^ 2 + base := by
  have major := whileSumBound_quadratic (fun _ => outerGuard.val) price
    (stop := n) (g := outerGuard.val) (a := testCost.val + workCost.val + 10)
    (b := testCost.val + 11 + 100) (fun _ _ => le_rfl)
    (by intro i _; simp only [price, whileLinearBound, Nat.add_assoc]; exact le_rfl)
  have small := Nat.mul_le_mul_left (outerGuard.val + (testCost.val + 11 + 100) + 10)
    (Nat.le_self_pow (n := 2) (by decide) n)
  unfold budget rate base
  rw [Nat.add_mul]
  omega

/-- Quadratic time and a constant number of physical words. -/
theorem resources :
    count.TimeSpaceOParsed some (fun _ => True) (fun n => n ^ 2) (fun _ => 1) := by
  refine TimeSpaceOParsed.of_footprint measured (by intros; trivial) ?_ ?_
  · refine ⟨rate, base, ?_⟩
    intro raw input parsed _
    cases Option.some.inj parsed
    exact budget_le raw
  · program_envelope

end Complexity.Examples.Triangle
