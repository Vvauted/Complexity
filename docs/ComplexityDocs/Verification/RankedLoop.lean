/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep
import Complexity.Data.Nat.Log

/-!
# Reusing a loop's progress proof

[Loop budgets](ComplexityDocs/Verification/LoopBudgets.html) ·
[Fragment costs](ComplexityDocs/Verification/FragmentCost.html)

Use `RankedLoop` when a continuation decreases a natural rank and the
number of rounds depends on the data. Its `total` and `measured` rules
share the same invariant, guard, transition and exit facts.

## A guard that changes the heap

Starting with a zero counter, halve the first cell of a buffer in place.
The guard writes the quotient and tests whether it is positive. The body
counts positive quotients. For input 13 the guard writes 6, 3, 1 and 0.
The counter finishes at 3. Even the last, false guard changes the cell.

The two outer locals are the counter and the buffer. Inside the write
the quotient and the old cell value sit in front of those locals.
-/

namespace ComplexityDocs.Verification.RankedLoop

open Complexity.Language Ram.LanguageCompiler

private def program : Program [] := ⟨fun fn => Fin.elim0 fn⟩

private def halve : Stmt [] [.nat, .buffer .nat] .bool :=
  .read (kind := .nat) (.var (.there .here)) (.nat 0)
    (.letPrim (.div (.var .here) (.nat 2))
      (.seq (.write (kind := .nat) (.var (.there (.there (.there .here)))) (.nat 0) (.var .here))
        (.letPrim (.lt (.nat 0) (.var .here)) (.ret (.var .here)))))

private def count : Stmt [] [.nat, .buffer .nat] .unit :=
  .assign .here (.add (.var .here) (.nat 1))

private def locals (xs : Buffer .nat) (k : Nat) : Env [.nat, .buffer .nat] :=
  Env.cons k (Env.cons xs Env.empty)

/-!
## Record the progress once

The index `(n, k)` records the old cell and counter. At entry the cell
holds `n`. On a true test it holds `n / 2`, the counter still equals `k`,
and exactly one binary digit has been removed. The rank is `Nat.log2 n`.
For both 0 and 1 the rank is zero and the guard writes zero.
-/

private def roundState (xs : Buffer .nat) (input : Nat) (i : Nat × Nat) (cell : Nat)
    (s : State [.nat, .buffer .nat]) : Prop :=
  s.locals = locals xs i.2 ∧ s.heap.read xs 0 = .ok cell ∧
    i.1 ≤ input ∧ i.2 + i.1.log2 = input.log2

private def done (xs : Buffer .nat) (input : Nat) (s : State [.nat, .buffer .nat]) : Prop :=
  s.locals = locals xs input.log2 ∧ s.heap.read xs 0 = .ok 0

private def scan (xs : Buffer .nat) (input : Nat) : RankedLoop program halve count (Nat × Nat) where
  rank := fun i => i.1.log2
  invariant := fun i => roundState xs input i i.1
  active := fun i s => roundState xs input i (i.1 / 2) s ∧ i.1.log2 = (i.1 / 2).log2 + 1
  normal := done xs input
  returned := fun _ _ => False
  test := by
    rintro ⟨n, k⟩ ⟨env, heap⟩ ⟨rfl, read, le, bits⟩
    obtain ⟨after, written⟩ := Heap.write_exists_of_read read (n / 2)
    rw [halve, TotalWP.read_iff]
    refine ⟨n, read, ?_⟩
    rw [TotalWP.letPrim_iff, TotalWP.seq_iff, TotalWP.write_iff]
    refine ⟨after, written, ?_⟩
    rw [TotalWP.letPrim_iff, TotalWP.ret_iff]
    change if decide (0 < n / 2) then _ else _
    simp only [decide_eq_true_eq]
    have stored := Heap.read_write written
    split
    · refine ⟨⟨rfl, stored, le, bits⟩, ?_⟩
      have step := Nat.clog_div_succ_add_one (by decide : 1 < 2) (by omega : 0 < n)
      rw [Nat.clog_two_succ_eq_log2 (by omega : n / 2 ≠ 0),
        Nat.clog_two_succ_eq_log2 (by omega : n ≠ 0)] at step
      exact (Nat.succ.inj step).symm
    · have zero : n / 2 = 0 := by omega
      have small : n.log2 = 0 := by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
      dsimp only at bits
      have answer : k = input.log2 := by omega
      rw [zero] at stored
      exact ⟨congrArg (locals xs) answer, stored⟩
  advance := by
    rintro ⟨n, k⟩ ⟨env, heap⟩ ⟨⟨rfl, read, le, bits⟩, digit⟩
    rw [count, TotalWP.assign_iff]
    refine ⟨(n / 2, k + 1), ⟨rfl, read, (Nat.div_le_self n 2).trans le, ?_⟩, ?_⟩
    all_goals
      dsimp only at bits digit ⊢
      omega

variable {xs : Buffer .nat} {input w limit depth cursor : Nat} {heap : Heap}

private theorem initial (read : heap.read xs 0 = .ok input) :
    (scan xs input).invariant (input, 0) ⟨locals xs 0, heap⟩ :=
  ⟨rfl, read, le_rfl, Nat.zero_add _⟩

example (read : heap.read xs 0 = .ok input) :
    TotalWP program (.while halve count) (done xs input) (fun _ _ => False)
      ⟨locals xs 0, heap⟩ :=
  (scan xs input).total (initial read)

/-!
## Add readiness and prices

`fragment_cost%` prices the read, division, write and final comparison
without unfolding the proof of the guard.
The guard needs the buffer length, the observed cell and the divisor to
fit. The body uses the digit equation to bound the next counter. Neither
callback proves another decrease or reconstructs the write.
-/

private def guardPrice := fragment_cost% program halve

private def bodyPrice := fragment_cost% program count

private theorem measured (read : heap.read xs 0 = .ok input) (lengthFits : xs.length < 2 ^ w)
    (fits : input < 2 ^ w) (two : 2 < 2 ^ w) :
    ArenaMeasured program w limit depth (.while halve count)
      (fun finish ctrl last steps =>
        (ctrl.Satisfies (done xs input) (fun _ _ => False) finish ∧ last = cursor) ∧
        steps ≤ RankedLoop.bound guardPrice.val bodyPrice.val input.log2)
      ⟨locals xs 0, heap⟩ cursor := by
  refine (scan xs input).measured guardPrice bodyPrice (initial read) ?_ ?_
  · rintro ⟨n, k⟩ ⟨env, current⟩ ⟨rfl, cell, le, _⟩ after again tested
    have small : n < 2 ^ w := le.trans_lt fits
    have half : n / 2 < 2 ^ w := (Nat.div_le_self n 2).trans_lt small
    arena_ready
    intro x loaded _ _ _
    have same : x = n := Except.ok.inj (loaded.symm.trans cell)
    subst x
    arena_ready
    change (if decide (0 < n / 2) then 1 else 0) < 2 ^ w
    split <;> omega
  · rintro ⟨n, k⟩ ⟨env, current⟩ ⟨⟨rfl, _, _, bits⟩, digit⟩ after ctrl acted success
    dsimp only at bits digit
    have room : input.log2 < 2 ^ w := by
      by_cases h : input = 0
      · subst input
        exact Nat.two_pow_pos _
      exact ((Nat.log2_lt h).mpr fits).trans Nat.lt_two_pow_self
    have next : k + 1 < 2 ^ w := by omega
    have currentFits : k < 2 ^ w := by omega
    have one : 1 < 2 ^ w := by omega
    arena_ready

/-!
A normal continuation pays the two fragments and ten control steps.
The final allowance covers a false guard with eleven control steps or
a direct return with seventeen. These are upper bounds on one actual
execution. A fixed cursor allows the write above. For changing cursors
or state-dependent prices use `ArenaMeasured.while_wellFounded`.

## Check the boundary

With input one there are no continuations. The single guard still
changes the heap. Keeping the cursor fixed cannot justify reusing the
original observation.
-/

example (read : heap.read xs 0 = .ok 1) (lengthFits : xs.length < 2 ^ w) (two : 2 < 2 ^ w) :
    ArenaMeasured program w limit depth (.while halve count)
      (fun finish ctrl last steps =>
        ctrl = .normal ∧ finish.heap ≠ heap ∧ finish.heap.read xs 0 = .ok 0 ∧
        last = cursor ∧ steps ≤ guardPrice.val + bodyPrice.val + 17)
      ⟨locals xs 0, heap⟩ cursor := by
  refine (measured read lengthFits (by omega) two).mono_post ?_
  rintro finish ctrl last steps ⟨⟨observed, rfl⟩, paid⟩
  cases ctrl with
  | returned _ | fault _ => exact False.elim observed
  | normal =>
    have cleared : finish.heap.read xs 0 = .ok 0 := observed.2
    refine ⟨rfl, ?_, cleared, rfl, ?_⟩
    · intro same
      rw [same, read] at cleared
      cases cleared
    · simpa only [RankedLoop.bound, show Nat.log2 1 = 0 by rfl, Nat.mul_zero, Nat.zero_add]
        using paid

/-!
The source proof accepts arbitrarily large natural numbers. If the
initial cell exceeds the word range, even a measurement with a trivial
postcondition is impossible. Every loop path must load that cell.
-/

example (read : heap.read xs 0 = .ok input) (large : 2 ^ w ≤ input) :
    ¬ ArenaMeasured program w limit depth (.while halve count)
      (fun _ _ _ _ => True) ⟨locals xs 0, heap⟩ cursor := by
  have impossible {after : State [.nat, .buffer .nat]} {again : Bool} {last : Nat}
      {tested : Exec program halve ⟨locals xs 0, heap⟩ after (.returned again)}
      (ready : ArenaReady tested w limit depth cursor last) : False := by
    cases ready with
    | read lengthFits indexFits small tail =>
      rename_i value _ loaded _
      have same : value = input := Except.ok.inj (loaded.symm.trans read)
      subst value
      exact Nat.not_lt_of_le large small
  rintro ⟨_, _, _, _, _, ready, _, _⟩
  cases ready with
  | whileFalse test | whileTrue test _ _ | whileReturn test _ => exact impossible test

end ComplexityDocs.Verification.RankedLoop
