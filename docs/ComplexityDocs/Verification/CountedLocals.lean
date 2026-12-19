/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Locals

/-!
# Measuring a counted loop from its local values

[Loop budgets](ComplexityDocs/Verification/LoopBudgets.html) ·
[Loop contracts](ComplexityDocs/Verification/Loops.html)

Use `ArenaMeasured.while_count_locals` when the index determines the complete
tuple of locals and the arena cursor stays fixed. Supply the loop's `view`,
the stopping index, a function `locals` giving that tuple and two functions
`test` and `work` bounding the guard and body at each index. For a generated
loop, use its `View`, `Guard` and `Body`. Include frozen captures in the tuple.

## Measure a suffix

This one-variable loop compares a counter with a literal stop and increments
it by one. The counter starts at any `start ≤ stop`. Its local tuple at
index `i` is `(i, ())`. The guard proof gets `start ≤ i` and `i ≤ stop`,
while the body proof gets `start ≤ i` and `i < stop`. Both start directly
at `⟨view.symm (locals i), heap⟩` with the given cursor.

The comparison and Boolean return each cost four steps. The addition costs
four. The measured statement rules check these charges and require the
operands and results to fit the word width.
-/

namespace ComplexityDocs.Verification.CountedLocals

open Complexity.Language Ram.LanguageCompiler Ram.LanguageCompiler.StmtCostBound

private def view : Env [.nat] ≃ Nat × Unit :=
  Env.equivProd.trans (Equiv.prodCongr (Equiv.refl _) Env.equivUnit)

private def testCounter (stop : Nat) : Stmt [] [.nat] .bool :=
  .letPrim (.lt (.var .here) (.nat stop)) (.ret (.var .here))

private def increment : Stmt [] [.nat] .nat :=
  .assign .here (.add (.var .here) (.nat 1))

variable {program : Program []} {w limit depth cursor start stop : Nat}

private theorem rounds (heap : Heap) (inside : start ≤ stop) (fits : stop < 2 ^ w) :
    ArenaMeasured program w limit depth (.while (testCounter stop) increment)
      (fun finish control finalCursor steps =>
        (control = .normal ∧ view finish.locals = (stop, ()) ∧ finalCursor = cursor) ∧
          steps ≤ whileSumBound (fun _ => 8) (fun _ => 4) start stop)
      ⟨view.symm (start, ()), heap⟩ cursor := by
  refine ArenaMeasured.while_count_locals view stop (fun i => (i, ()))
    (fun _ => 8) (fun _ => 4) ?_ ?_ inside
  · intro i _ _ within
    refine ArenaMeasured.letPrim ⟨within.trans_lt fits, fits⟩ ?_
    refine ArenaMeasured.ret ?_ ⟨⟨rfl, rfl, rfl⟩, le_rfl⟩
    change (if decide (i < stop) then 1 else 0) < 2 ^ w
    simp only [decide_eq_true_eq]
    split <;> omega
  · intro i _ _ active
    refine ArenaMeasured.assign ?_ ⟨⟨rfl, rfl, rfl⟩, le_rfl⟩
    have nextFits : i + 1 < 2 ^ w := lt_of_le_of_lt active fits
    exact ⟨active.trans fits, lt_of_le_of_lt (Nat.le_add_left 1 i) nextFits, nextFits⟩

/-!
## Return the final counter

`continue_locals` puts the final tuple back into the state expected by the
next statement. Introduce the actual final heap, the loop's step count and
the proof that the count fits the sum. Here the sequence adds two steps
and the return adds four. With constant prices, `whileSumBound_const`
rewrites the loop budget as a linear bound on the number of rounds.
-/

example (heap : Heap) (inside : start ≤ stop) (fits : stop < 2 ^ w) :
    ArenaMeasured program w limit depth
      (.seq (.while (testCounter stop) increment) (.ret (.var .here)))
      (fun _ control finalCursor steps =>
        control = .returned stop ∧ finalCursor = cursor ∧
          steps ≤ whileLinearBound 8 4 (stop - start) + 2 + 4)
      ⟨view.symm (start, ()), heap⟩ cursor := by
  refine ArenaMeasured.seq ?_
  refine (rounds heap inside fits).continue_locals ?_
  intro finalHeap steps paid
  rw [whileSumBound_const] at paid
  exact ArenaMeasured.ret fits ⟨rfl, rfl, Nat.add_le_add_right (Nat.add_le_add_right paid 2) 4⟩

/-!
## Start at the stopping index

This guard just returns false. The only price we need to justify is
`test stop`. The body can be any statement because there is no index
between `stop` inclusive and `stop` exclusive. Even here the measured loop
includes the guard and eleven control steps.
-/

example (heap : Heap) (body : Stmt [] [.nat] .nat) (test work : Nat → Nat)
    (enough : 4 ≤ test stop) :
    ArenaMeasured program w limit depth (.while (.ret (.bool false)) body)
      (fun finish control finalCursor steps =>
        control = .normal ∧ finish.locals = view.symm (stop, ()) ∧
          finalCursor = cursor ∧ steps ≤ test stop + 11)
      ⟨view.symm (stop, ()), heap⟩ cursor := by
  refine (ArenaMeasured.while_count_locals view stop (fun i => (i, ()))
    test work ?_ ?_ (le_refl stop)).continue_locals ?_
  · intro i _ lo hi
    obtain rfl := le_antisymm hi lo
    exact ArenaMeasured.ret (Nat.two_pow_pos w) ⟨⟨by simp, rfl, rfl⟩, enough⟩
  · intro i _ lo active
    exact (not_lt_of_ge lo active).elim
  · intro finalHeap steps paid
    rw [whileSumBound_self] at paid
    exact ⟨rfl, rfl, rfl, paid⟩

/-!
Both fragments must work for every heap. The continuation sees the heap
left by the last guard. No heap equality or separation of aliases follows
from the fixed cursor. If a proof needs a heap observation across rounds
or a changing cursor, use `ArenaMeasured.while_count_sum`. For an early
return from the body, use `ArenaMeasured.while_wellFounded`.
-/

end ComplexityDocs.Verification.CountedLocals
