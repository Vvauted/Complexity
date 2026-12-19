/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange

/-!
# Reading from observed arrays

[Readiness steps](ComplexityDocs/Verification/ReadyStep.html) ·
[Heap frames](ComplexityDocs/Verification/FrameAutomation.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange`.
When `arena_ready` stops at the callback for a successful read, use
`arena_read using obs, small`. Supply the contents of the view at the
heap of the read and a word bound on its elements. The continuation sees
the actual array element and its range. The successful execution supplies
the array index bound. If the descriptor length fits, `arena_ready`
derives the index word bound by transitivity.
-/

namespace ComplexityDocs.Verification.ReadRange

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
  {h : Heap} {w limit depth cursor i : Nat}

example {kind : CellTy} {xs : Buffer kind} {a : Array (CellValue kind)}
    {finish : State [.buffer kind]}
    (execution : Exec program
      (.read (kind := kind) (.var .here) (.nat i) .skip : Stmt _ [.buffer kind] .unit)
      ⟨Env.cons xs Env.empty, h⟩ finish .normal)
    (size : xs.length < 2 ^ w)
    (obs : xs.Contents h a)
    (small : ∀ j (hj : j < a.size), ValueFits w (kind.toValue a[j])) :
    ArenaReady execution w limit depth cursor cursor := by
  fail_if_success solve | clear small; arena_ready
  arena_ready
  arena_read using obs, small
  arena_ready

/-!
## Using the observed value in a branch

This fragment returns zero for a zero cell and increments any other cell.
Append `as hi` to name the recovered bound. The extra arithmetic premise
justifies the increment. The range of the loaded value alone would allow
the largest representable word. As above, the index fits by transitivity
from the successful read and the descriptor range.
-/

variable {xs : Buffer .nat} {a : Array Nat} {after : State [.buffer .nat]}

private def bumpNonzero (i : Nat) : Stmt signatures [.buffer .nat] .nat :=
  .read (kind := .nat) (.var .here) (.nat i)
    (.letPrim (.eq (.var .here) (.nat 0))
      (.ite (.var .here) (.ret (.nat 0))
        (.letPrim (.add (.var (.there .here)) (.nat 1)) (.ret (.var .here)))))

example {result : Nat}
    (execution : Exec program (bumpNonzero i)
      ⟨Env.cons xs Env.empty, h⟩ after (.returned result))
    (size : xs.length < 2 ^ w) (positive : 0 < w)
    (obs : xs.Contents h a)
    (room : ∀ j (hj : j < a.size), a[j] + 1 < 2 ^ w) :
    ArenaReady execution w limit depth cursor cursor := by
  have small (j : Nat) (hj : j < a.size) : a[j] < 2 ^ w :=
    Nat.lt_trans (Nat.lt_succ_self _) (room j hj)
  arena_ready
  arena_read using obs, small as hi
  have incrementFits := room i hi
  arena_ready

/-!
## Reading a view after a write

The same handle can denote different contents after a write. The entry
observation fails at the new heap. Disjointness transports it, even for
two views of one object. Index zero below is relative to the view.
-/

example {object offset length j value : Nat} {next : Heap}
    (obs : (⟨object, offset + 1, length⟩ : Buffer .nat).Contents h a)
    (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w)
    (written : h.write xs j value = .ok next)
    (separated : xs.Disjoint (⟨object, offset + 1, length⟩ : Buffer .nat))
    (size : length < 2 ^ w)
    (execution : Exec program
      (.read (kind := .nat) (.var .here) (.nat 0) .skip : Stmt _ [.buffer .nat] .unit)
      ⟨Env.cons ⟨object, offset + 1, length⟩ Env.empty, next⟩ after .normal) :
    ArenaReady execution w limit depth cursor cursor := by
  arena_ready
  fail_if_success arena_read using obs, small
  arena_read using obs.write_of_disjoint written separated, small
  arena_ready

/-!
## A successful read can exceed the word range

Even when the continuation discards the cell, readiness requires the
loaded value to fit. `obs.getElem_of_read loaded` also works directly in
proofs about the successful execution.
-/

example (execution : Exec program
      (.read (kind := .nat) (.var .here) (.nat i) .skip : Stmt _ [.buffer .nat] .unit)
      ⟨Env.cons xs Env.empty, h⟩ after .normal)
    (obs : xs.Contents h a) (large : ∀ j (hj : j < a.size), 2 ^ w ≤ a[j]) :
    ¬ ArenaReady execution w limit depth cursor cursor := by
  intro ready
  cases ready with
  | read _ _ fits _ =>
    obtain ⟨hi, rfl⟩ := obs.getElem_of_read (i := i) (by assumption)
    exact Nat.not_lt_of_ge (large i hi) fits

end ComplexityDocs.Verification.ReadRange
