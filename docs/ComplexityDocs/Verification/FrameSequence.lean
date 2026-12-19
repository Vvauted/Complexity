/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.FrameSequence
import Complexity.Language.Heap.FrameRules

/-!
# Keep a view across a sequence of updates

[Borrowed views](ComplexityDocs/Verification/FrameAutomation.html) ·
[Single-cell contracts](ComplexityDocs/Verification/CellUpdate.html)

Import `Complexity.Language.Heap.FrameSequence`. Let `heap i` be the source
heap after `i` calls. For each `i < n`, supply a frame from `heap i` to
`heap (i + 1)`. A call returning a `Buffer.CellUpdate` already provides
this proof in its `frame` field. For a direct write use `write_singleton`.
The caller still establishes that the heaps belong to the execution.

`Heap.PreservesOutside.prefix heap allowed step` permits changes in
`⋃ i < n, allowed i`. These sets can overlap or include cells a branch
left unchanged. An empty prefix permits no changes and needs no call.
-/

namespace ComplexityDocs.Verification.FrameSequence

open Complexity.Language

example (heap : Nat → Heap) (allowed : Nat → Set (Nat × Nat)) :
    Heap.PreservesOutside ∅ (heap 0) (heap 0) := by
  simpa using Heap.PreservesOutside.prefix heap allowed (n := 0)
    (fun i hi => (Nat.not_lt_zero i hi).elim)

/-!
## Write a prefix and keep the tail

The writer visits indices `0` through `n - 1`. The reader starts at `n`
in the very same buffer. The views may overlap. Only the absolute
destinations have to miss the reader. `Buffer.slice_bounds` comes from
`Complexity.Language.Heap.FrameRules`.
-/

example (heap : Nat → Heap) {xs tail : Buffer .nat} {n count : Nat}
    {values : Array Nat} {value : Nat → Nat}
    (sliced : xs.slice n count = .ok tail) (observed : tail.Contents (heap 0) values)
    (written : ∀ i, i < n → (heap i).write xs i (value i) = .ok (heap (i + 1))) :
    tail.Contents (heap n) values := by
  refine Heap.PreservesOutside.contents_prefix heap (fun i => {(xs.object, xs.offset + i)})
    (fun i hi => Heap.PreservesOutside.write_singleton (written i hi)) observed ?_
  obtain ⟨_, offset, _, _⟩ := Buffer.slice_bounds sliced
  intro i hi j hj
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-!
## Use a common region

If every write targets the same permitted region, `prefix_const` keeps
that region directly. The same cell may be written more than once.
-/

example (heap : Nat → Heap) {xs : Buffer .bool} {n : Nat} {index : Nat → Nat}
    {region : Set (Nat × Nat)}
    (written : ∀ i, i < n → (heap i).write xs (index i) true = .ok (heap (i + 1)))
    (inside : ∀ i, i < n → (xs.object, xs.offset + index i) ∈ region) :
    Heap.PreservesOutside region (heap 0) (heap n) :=
  Heap.PreservesOutside.prefix_const heap fun i hi =>
    Heap.PreservesOutside.write (written i hi) (inside i hi)

/-!
## Check all steps, including earlier aliases

The writer covers absolute cells 1 and 2. The reader covers 0 and 1.
The last write misses the reader, but the first write changed its second
element from 7 to 0. Distinct handles alone cannot justify preservation.
-/

example : ∃ (heap : Nat → Heap) (xs view : Buffer .nat),
    xs ≠ view ∧ (∀ i, i < 2 → (heap i).write xs i 0 = .ok (heap (i + 1))) ∧
      view.Contents (heap 0) #[4, 7] ∧ ¬view.Contents (heap 2) #[4, 7] := by
  let xs : Buffer .nat := ⟨0, 1, 2⟩
  let view : Buffer .nat := ⟨0, 0, 2⟩
  let heap : Nat → Heap
    | 0 => ⟨#[.buffer .nat #[4, 7, 9]]⟩
    | 1 => ⟨#[.buffer .nat #[4, 0, 9]]⟩
    | _ => ⟨#[.buffer .nat #[4, 0, 0]]⟩
  have written : ∀ i, i < 2 → (heap i).write xs i 0 = .ok (heap (i + 1)) := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have seen : view.Contents (heap 0) #[4, 7] := ⟨#[4, 7, 9], rfl, by decide, rfl⟩
  fail_if_success
    have kept : view.Contents (heap 2) #[4, 7] := by
      refine Heap.PreservesOutside.contents_prefix heap (fun i => {(xs.object, xs.offset + i)})
        (fun i hi => Heap.PreservesOutside.write_singleton (written i hi)) seen ?_
      intro i hi j hj
      simp only [xs, view, Set.mem_singleton_iff, Prod.mk.injEq] at hj ⊢
      omega
  refine ⟨heap, xs, view, by decide, written, seen, ?_⟩
  have actual : view.Contents (heap 2) #[4, 0] := ⟨#[4, 0, 0], rfl, by decide, rfl⟩
  exact fun stale => (by decide : #[4, 0] ≠ #[4, 7]) (actual.unique stale)

end ComplexityDocs.Verification.FrameSequence
