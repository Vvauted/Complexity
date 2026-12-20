/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.Path

/-!
# Following a known source path

A program stores a sample in cell zero and reads it back. If the sample is
below the limit, it returns the value it read. Otherwise it clears a flag
in cell one. Can we prove the early return without assuming the flag exists?

Use `source_path` on a source `TotalWP` goal. Supply successful access
equations and the comparison that selects the branch. The tactic follows
the statements and leaves the mathematical postcondition to you. Machine
capacity, running time and space bounds require separate proofs.
-/

namespace ComplexityDocs.Verification.SourcePath

open Complexity.Language

variable {signatures : List Signature}

/-- The comparison binds a Boolean above the sample, so the return reads
the next variable down. -/
def checkSample (limit : Nat) : Stmt signatures [.buffer .nat] .nat :=
  .read (.var .here) (.nat 0)
    (.letPrim (.lt (.var .here) (.nat limit))
      (.ite (.var .here) (.ret (.var (.there .here))) .skip))

/-- Only normal completion of the check reaches the flag store. -/
def storeSample (sample limit : Nat) : Stmt signatures [.buffer .nat] .nat :=
  .seq (.write (.var .here) (.nat 0) (.nat sample))
    (.seq (checkSample limit) (.write (.var .here) (.nat 1) (.nat 0)))

variable (program : Program signatures) {xs : Buffer .nat} {initial finish : Heap}
    {sample limit : Nat}

/-- The normal postcondition rules out falling through. The return must
deliver the sample and leave the heap produced by the first store. -/
theorem returnSample (written : initial.write xs 0 sample = .ok finish)
    (small : sample < limit) :
    TotalWP program (storeSample sample limit) (fun _ => False)
      (fun result state => result = sample ∧ state.heap = finish)
      ⟨Env.cons xs Env.empty, initial⟩ := by
  source_path using [Heap.read_write written]
  exact ⟨rfl, rfl⟩

/-!
## Inspecting a blocked read

The store equation identifies the next heap. A read on the initial heap
cannot justify a read on that next heap, even at the same index. The first
`source_path` stops at the read. Prove the missing equation locally with
`rw [Heap.read_write written]`, then run `source_path` again. It uses the
new equation and the original comparison.
-/

example {old other : Nat} {ys : Buffer .nat} {alternate : Heap}
    (_earlier : initial.read ys 0 = .ok old)
    (_stale : initial.read xs 0 = .ok sample)
    (_different : initial.write xs 0 other = .ok alternate)
    (written : initial.write xs 0 sample = .ok finish)
    (small : sample < limit) :
    TotalWP program (storeSample sample limit) (fun _ => False)
      (fun result state => result = sample ∧ state.heap = finish)
      ⟨Env.cons xs Env.empty, initial⟩ := by
  -- An unmatched payload cannot justify the store, even with a later read.
  fail_if_success
    have loaded := Heap.read_write written
    clear written
    solve | source_path; exact ⟨rfl, rfl⟩
  -- A successful read alone does not select the return branch.
  fail_if_success
    clear small
    solve | source_path using [Heap.read_write written]; exact ⟨rfl, rfl⟩
  -- Neither earlier read supplies the observation at finish.
  fail_if_success (solve | source_path; exact ⟨rfl, rfl⟩)
  source_path
  fail_if_success source_path
  have loaded : finish.read xs 0 = .ok sample := by
    rw [Heap.read_write written]
  change TotalWP program (checkSample limit) _ _ ⟨Env.cons xs Env.empty, finish⟩
  source_path
  exact ⟨rfl, rfl⟩

end ComplexityDocs.Verification.SourcePath
