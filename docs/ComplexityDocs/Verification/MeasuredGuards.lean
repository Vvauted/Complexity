/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume

/-!
# Reading at the smaller of two candidate indices

A caller has a pivot and a buffer. The callee returns another candidate.
The postcondition promises that at least one index is in bounds at the
returned heap. Neither candidate is known to be safe on its own.

Use `arena_resume +guards as i heap post fits` on the continuation. The
tactic introduces the result, heap, postcondition and word range. At the
comparison it keeps the original Boolean equality and also gives each
branch its own arithmetic fact. When `i < pivot`, the disjunction implies
that `i` is valid. Otherwise it implies that `pivot` is valid. The two
`fail_if_success` checks try to prove safety of the unselected index.

Each branch stops before its read. Supply the heap observation and word
ranges to `ArenaReturns.read`. Leave the price open with `apply Exists.intro`
so the read and return rules fill both arms. The final `rfl` checks the
comparison, reads, returns and unequal jumps. The resulting 16 steps cover
only this continuation, excluding the callee and invocation overhead.
-/

namespace ComplexityDocs.Verification.MeasuredGuards

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature}

/-- The locals are the returned index, pivot and buffer, in that order. -/
def readSmaller : Stmt signatures [.nat, .nat, .buffer .nat] .nat :=
  .letPrim (.lt (.var .here) (.var (.there .here)))
    (.ite (.var .here)
      (.read (.var (.there (.there (.there .here)))) (.var (.there .here)) (.ret (.var .here)))
      (.read (.var (.there (.there (.there .here)))) (.var (.there (.there .here)))
        (.ret (.var .here))))

/-- Infer a uniform core bound for the continuation alone at the same cursor. -/
theorem readSmaller_bound (program : Program signatures) (w limit depth cursor pivot : Nat)
    (xs : Buffer .nat) (values : Array Nat) (pivotFits : pivot < 2 ^ w)
    (viewFits : xs.length < 2 ^ w) (small : ∀ k (hk : k < values.size), values[k] < 2 ^ w) :
    ∃ price, (∀ (i : Nat) (heap : Heap),
      xs.Contents heap values ∧ (i < values.size ∨ pivot < values.size) →
      ValueFits w (τ := .nat) i →
      ArenaReturns program w limit depth readSmaller
        (State.cons i ⟨Env.cons pivot (Env.cons xs Env.empty), heap⟩) cursor cursor price) ∧
      price = 4 + max (5 + 4 + 3) (5 + 4 + 2) := by
  apply Exists.intro
  constructor
  · arena_resume +guards as i heap post fits
    · fail_if_success have : pivot < values.size := by omega
      have h : i < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small i h)
        (ArenaReturns.ret (small i h))
    · fail_if_success have : i < values.size := by omega
      have h : pivot < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small pivot h)
        (ArenaReturns.ret (small pivot h))
  · rfl

end ComplexityDocs.Verification.MeasuredGuards
