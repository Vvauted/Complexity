/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-!
# Reading at the smaller of two candidate indices

A caller has a pivot and a buffer. The callee returns another candidate.
The postcondition promises that at least one index is in bounds at the
returned heap. Neither candidate is known to be safe on its own.

Use `arena_resume +guards as i heap post fits` on the continuation. The
tactic introduces the result, heap, postcondition and word range. At the
comparison it keeps the original Boolean equality and also gives each
branch its own arithmetic fact. When `i < pivot`, the disjunction implies
that `i` is valid. Otherwise it implies that `pivot` is valid. The arithmetic
checks show that the unselected index need not be safe.

Each branch stops before its read. Once the index is proved valid, use
`arena_return_step +reads` with the corresponding read equation. The
contents exposed by `arena_resume` connect the payload to `small` on the
actual returned heap.
The descriptor still needs `viewFits`. A missing equation leaves the
read pending, and a missing range can leave a width obligation.

Leave the price open with `apply Exists.intro`. The final `rfl` checks
the comparison, reads, returns and unequal jumps. The resulting 16 steps
cover only this continuation, excluding the callee and invocation overhead.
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
      fail_if_success solve | arena_return_step +reads
      arena_return_step +reads using [post.1.read h]
    · fail_if_success have : i < values.size := by omega
      have h : pivot < values.size := by omega
      arena_return_step +reads using [post.1.read h]
  · rfl

/-!
## What a successful read establishes

In isolation the read and return cost five and four instructions. A read
equation fixes the location and value. It supplies neither word range.
An open price can be inferred, but the caller must choose the width and
index. The checks below try complete proofs so a stopped read never
counts as a solution.
-/

example (program : Program signatures) (w limit depth cursor i v : Nat)
    (heap : Heap) (xs : Buffer .nat) (loaded : heap.read xs i = .ok v)
    (view : xs.length < 2 ^ w) (payload : v < 2 ^ w) :
    ∃ width j, ArenaReturns program width limit depth
      (.read (.var (.there .here)) (.var .here) (.ret (.var .here)) :
        Stmt signatures [.nat, .buffer .nat] .nat)
      ⟨Env.cons j (Env.cons xs Env.empty), heap⟩ cursor cursor (readCodeSize + 4) := by
  fail_if_success solve | apply Exists.intro; refine ⟨i, ?_⟩; arena_return_step +reads
  refine ⟨w, ?_⟩
  fail_if_success solve | apply Exists.intro; arena_return_step +reads
  refine ⟨i, ?_⟩
  fail_if_success solve | clear view; arena_return_step +reads
  fail_if_success solve | clear payload; arena_return_step +reads
  generalize same : heap = other
  fail_if_success solve | clear same; arena_return_step +reads
  subst other
  generalize offset : i = j
  fail_if_success solve | clear offset; arena_return_step +reads
  subst j
  generalize value : v = x at payload
  fail_if_success solve | clear value; arena_return_step +reads
  subst x
  fail_if_success
    have : ArenaReturns program w limit depth
      (.read (.var (.there .here)) (.var .here) (.ret (.var .here)) :
        Stmt signatures [.nat, .buffer .nat] .nat)
      ⟨Env.cons i (Env.cons xs Env.empty), heap⟩ cursor cursor (readCodeSize + 3) := by
      arena_return_step +reads
  arena_return_step +reads

end ComplexityDocs.Verification.MeasuredGuards
