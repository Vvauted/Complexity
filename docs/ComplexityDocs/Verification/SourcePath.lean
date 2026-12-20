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

## Constructing the store

If you start with contents and an index bound, use `source_path +access`.
It follows the read rules of `+reads` and also obtains the heap returned
by a store. An explicit successful write takes precedence, even if the
proof only observes one cell. When a second view overlaps the cell,
the next read may see the new value. The [view examples](ComplexityDocs/Verification/Store.html)
also show how to name each heap and equation with `heap_write` outside a WP.

## Using a helper

For a call, supply its `FunctionTotal` contract in execution order.
In the [cell update](ComplexityDocs/Verification/IntermediateCalls.html),
`source_path calls [putTotal mid, fetchTotal final 1]` uses the returned
index for a store, then proves the next input on the updated heap.
You can combine this with `+reads` and append `via embedding` when the
contracts come from the same imported table.

The tactic tries to prove each input from facts available before that
call. A missing input remains a separate goal before the final result.
Its proof cannot use the postcondition of the same call. A missing
observation between calls instead stops the path at that operation.
Supply the missing evidence and resume with just the remaining contracts.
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

/-!
## Reading Boolean flags

Enable `+reads` to use current contents at the program's index. A direct
read equation takes priority over a rule selected with `using`, which
in turn takes priority over contents. Supply evidence for the index
and transport snapshots across writes before resuming a blocked read.
-/

namespace Flags

variable {x y : Buffer .bool}
    {h mid : Heap} {i : Nat} {a : Array Bool}

private def load (i : Nat) : Stmt signatures [.buffer .bool] .bool :=
  .read (.var .here) (.nat i) (.ret (.var .here))

-- After the store, test the stale snapshot and the other view separately.
private theorem afterStore (old : x.Contents h #[true])
    (written : h.write x 0 false = .ok mid) (_other : y.Contents mid #[true]) :
    TotalWP program (.seq (.write (.var .here) (.nat 0) (.bool false)) (load 0))
      (fun _ => False) (fun v st => v = false ∧ st.heap = mid)
      ⟨Env.cons x Env.empty, h⟩ := by
  source_path +reads
  change TotalWP program (load 0) _ _ ⟨Env.cons x Env.empty, mid⟩
  have bound : 0 < (#[true] : Array Bool).size := by decide
  fail_if_success (clear _other; source_path +reads)
  fail_if_success (clear old; source_path +reads)
  have current : x.Contents mid #[false] := old.write written
  source_path +reads
  exact ⟨rfl, rfl⟩

-- With no store or successful read to imply a bound, remove it explicitly.
private theorem contents (obs : x.Contents h a) (hi : i < a.size) :
    TotalWP program (load i) (fun _ => False)
      (fun v st => v = a.getD i false ∧ st.heap = h)
      ⟨Env.cons x Env.empty, h⟩ := by
  fail_if_success (clear hi; source_path +reads)
  fail_if_success source_path
  source_path +reads
  exact ⟨by simp only [Array.getD, dif_pos hi]; rfl, rfl⟩

-- Reflexivity distinguishes the named result from both other representations.
private theorem direct (_obs : x.Contents h a) (_hi : i < a.size) (f : Nat → Bool)
    (_indexed : ∀ k, k < a.size → h.read x k = .ok (f k))
    (b : Bool) (known : h.read x i = .ok b) :
    TotalWP program (load i) (fun _ => False)
      (fun v st => v = b ∧ st.heap = h) ⟨Env.cons x Env.empty, h⟩ := by
  source_path +reads using [_indexed]
  exact ⟨rfl, rfl⟩

-- Select the function representation and let arithmetic prove the computed index.
private theorem selected (_obs : x.Contents h a) (hi : 2 + i ≤ a.size) (f : Nat → Bool)
    (indexed : ∀ k, k < a.size → h.read x k = .ok (f k)) :
    TotalWP program (load (i + 1)) (fun _ => False)
      (fun v st => v = f (i + 1) ∧ st.heap = h) ⟨Env.cons x Env.empty, h⟩ := by
  fail_if_success have : i + 1 < a.size := by assumption
  fail_if_success (clear _obs; source_path +reads)
  fail_if_success (clear _obs hi; source_path +reads using [indexed])
  source_path +reads using [indexed]
  exact ⟨rfl, rfl⟩

-- Supply the fallback explicitly. The desired result cannot fill it in,
-- and an unrelated proposition still needs its own proof.
private theorem determined (obs : x.Contents h a) (hi : i < a.size) (P : Prop) :
    TotalWP program (load i) (fun _ => False)
      (fun v st => v = a.getD i false ∧ st.heap = h)
      ⟨Env.cons x Env.empty, h⟩ := by
  have hidden : ∀ fallback : Bool, ∀ k, k < a.size →
      h.read x k = .ok (a.getD k fallback) := by
    intro fallback k hk
    simpa only [Array.getD, dif_pos hk] using obs.read hk
  have gated : ∀ k, k < a.size → P → h.read x k = .ok (a.getD k false) :=
    fun k hk _ => hidden false k hk
  clear obs
  fail_if_success (clear gated; source_path +reads using [hidden])
  fail_if_success source_path +reads using [gated]
  source_path +reads using [hidden, gated, hidden false]
  exact ⟨rfl, rfl⟩

end Flags

end ComplexityDocs.Verification.SourcePath
