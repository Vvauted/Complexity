/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellUpdate
import Complexity.Language.Heap.FrameRules

/-!
# A single-cell contract for a conditional write

[Correctness guide](ComplexityDocs/Verification.html) ·
[Borrowed views](ComplexityDocs/Verification/FrameAutomation.html)

Import `Complexity.Language.Heap.CellUpdate`. Use
`xs.CellUpdate initial finish values i hi new` in a helper's postcondition.
The proof `hi` bounds the local index in `values`. The fields `before` and
`contents` observe `values` and `values.set i new hi` on the two heaps.
The field `frame` allows a change only at `(xs.object, xs.offset + i)`.

Here the helper accepts a lower offer. The write supplies its own bound.
The skipped branch needs the original bound and returns the initial heap.
Either branch establishes the same postcondition. Execution and cost proofs
still use the branch that ran.
-/

namespace ComplexityDocs.Verification.CellUpdate

open Complexity.Language

example {xs : Buffer .nat} {initial finish : Heap} {values : Array Nat} {i offer : Nat}
    (observed : xs.Contents initial values) (hi : i < values.size)
    (branch : if offer < values[i] then initial.write xs i offer = .ok finish
      else finish = initial) :
    xs.CellUpdate initial finish values i hi (min offer values[i]) := by
  by_cases lower : offer < values[i]
  · rw [if_pos lower] at branch
    rw [Nat.min_eq_left lower.le]
    exact Buffer.CellUpdate.of_write observed branch
  · rw [if_neg lower] at branch
    rw [branch, Nat.min_eq_right (Nat.le_of_not_lt lower)]
    exact Buffer.CellUpdate.unchanged observed hi

/-!
At the call site, `update.read` gives the new value and `update.read_of_ne`
recovers an old element at any other valid index. Use `update.preservesOutside`
for a whole-view frame or pass a disjoint observation directly.
-/

example {xs ys : Buffer .nat} {initial finish : Heap} {values other : Array Nat}
    {i j new : Nat} {hi : i < values.size} (hj : j < values.size) (different : j ≠ i)
    (separated : xs.Disjoint ys) (observed : ys.Contents initial other)
    (update : xs.CellUpdate initial finish values i hi new) :
    finish.read xs j = .ok values[j] ∧ ys.Contents finish other :=
  ⟨update.read_of_ne hj different, update.contents_of_disjoint separated observed⟩

/-!
## Keep an overlapping reader across two calls

Two calls mark opposite ends of a Boolean range. The reader covers the
nonempty interior. It overlaps the writer, so `contents_of_disjoint`
cannot apply. Use `contents_of_miss` once per endpoint, passing the first
result at `middle` to the second call. The second frame also retains the
first mark. The combined frame permits changes at just the two endpoints.
-/

example {xs window : Buffer .bool} {initial middle finish : Heap}
    {values flags : Array Bool} {n : Nat} (positive : 0 < n)
    (sliced : xs.slice 1 n = .ok window) (observed : window.Contents initial flags)
    (lo : 0 < values.size) (hi : n + 1 < (values.set 0 true lo).size)
    (first : xs.CellUpdate initial middle values 0 lo true)
    (second : xs.CellUpdate middle finish (values.set 0 true lo) (n + 1) hi false) :
    ¬xs.Disjoint window ∧ window.Contents finish flags ∧ finish.read xs 0 = .ok true ∧
      Heap.PreservesOutside ({(xs.object, xs.offset + 0)} ∪ {(xs.object, xs.offset + (n + 1))})
        initial finish := by
  obtain ⟨same, offset, size, fits⟩ := Buffer.slice_bounds sliced
  have overlap : ¬xs.Disjoint window := by
    intro separated
    apply separated.location_ne (index := 1) (otherIndex := 0) (by omega) (by omega)
    exact Prod.ext same.symm (by simp [offset])
  have kept := first.contents_of_miss (by omega) observed
  exact ⟨overlap, second.contents_of_miss (by omega) kept,
    (second.read_eq_of_ne (by omega : 0 ≠ n + 1)).trans first.read,
    first.frame.trans_union second.frame⟩

/-!
## Check the boundary

At the first out-of-bounds index neither branch can justify an update.
In particular, skipping the write still requires a valid old element.
-/

example {xs : Buffer .nat} {initial finish : Heap} {values : Array Nat} {new : Nat}
    (observed : xs.Contents initial values) :
    initial.write xs values.size new ≠ .ok finish := by
  fail_if_success
    have skip := Buffer.CellUpdate.unchanged observed (i := values.size) (by omega)
  intro written
  exact Nat.lt_irrefl _ (observed.index_lt_size_of_write written)

/-!
Two different descriptors can name the same cell. Here index one of the
writer is index zero of the reader. An actual write invalidates the reader's
old observation, even though the handles differ.
-/

example : ∃ (xs reader : Buffer .nat) (initial finish : Heap),
    xs ≠ reader ∧ xs.CellUpdate initial finish #[4, 7] 1 (by decide) 3 ∧
      reader.Contents initial #[7] ∧ ¬reader.Contents finish #[7] := by
  let xs : Buffer .nat := ⟨0, 0, 2⟩
  let reader : Buffer .nat := ⟨0, 1, 1⟩
  let initial : Heap := ⟨#[.buffer .nat #[4, 7]]⟩
  let finish : Heap := ⟨#[.buffer .nat #[4, 3]]⟩
  have before : xs.Contents initial #[4, 7] := ⟨#[4, 7], rfl, by decide, rfl⟩
  have seen : reader.Contents initial #[7] := ⟨#[4, 7], rfl, by decide, rfl⟩
  have written : initial.write xs 1 3 = .ok finish := rfl
  have update := Buffer.CellUpdate.of_write before written
  have different : xs ≠ reader := by decide
  fail_if_success
    have kept := update.contents_of_disjoint different seen
  fail_if_success
    have kept := update.contents_of_miss (by decide) seen
  refine ⟨xs, reader, initial, finish, different, update, seen, ?_⟩
  intro stale
  have actual : finish.read reader 0 = .ok 3 := rfl
  exact (by decide : (3 : Nat) ≠ 7) (Except.ok.inj (actual.symm.trans
    (stale.read (index := 0) (by decide))))

end ComplexityDocs.Verification.CellUpdate
