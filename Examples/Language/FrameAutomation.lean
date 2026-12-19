/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation

/-!
# Logical frames across source heap effects

These proofs use actual source heap transitions. They check preservation of
old observations, deliberate mutation through aliases and failures of
unjustified frame claims.
-/

namespace Complexity.Language.Examples.FrameAutomation

/-- Two readers may be identical. Both observations survive allocation, a
write to the fresh object and a call permitted to change that object. -/
theorem sharedInputs {input other fresh : Buffer .nat} {h a b c : Heap}
    {xs ys : Array Nat} (left : input.Contents h xs) (right : other.Contents h ys)
    (alloc : h.alloc 4 0 = (fresh, a)) (written : a.write fresh 2 7 = .ok b)
    (call : fresh.PreservesOutside b c) :
    input.Contents c xs ∧ other.Contents c ys ∧ fresh.PreservesOutside h c := by
  refine ⟨?_, ?_, ?_⟩ <;> heap_frame

/-- Both writes use the same object as the observed slice. The second
writer even spans that slice, but the destination is just past its end. -/
theorem middleSlice {whole left middle : Buffer .nat} {i n : Nat} {xs : Array Nat}
    {h h₁ h₂ : Heap} (sliced : whole.slice 0 i = .ok left)
    (slice : whole.slice i n = .ok middle) (observed : middle.Contents h xs)
    (first : h.write left 0 3 = .ok h₁) (second : h₁.write whole (i + n) 4 = .ok h₂) :
    left.Disjoint middle ∧ middle.Contents h₂ xs ∧ whole.PreservesOutside h h₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> heap_frame

/-- A write through an alias updates the observed native array. The second
write through the same handle misses this view. -/
theorem aliasUpdate {writer view : Buffer .nat} {xs : Array Nat} {h h₁ h₂ : Heap}
    (observed : view.Contents h xs) (same : writer.object = view.object)
    (offset : view.offset = writer.offset + 1) (bound : 0 < xs.size)
    (first : h.write writer 1 9 = .ok h₁) (second : h₁.write writer 0 2 = .ok h₂) :
    view.Contents h₂ (xs.set 0 9 bound) := by
  fail_if_success have : view.Contents h₂ xs := by heap_frame
  fail_if_success have : writer.Disjoint view := by heap_frame
  heap_frame

/-- Construct an actual allocation and two writes. The initial array
cannot still describe the result, even through the very same handle. -/
theorem fillTwo (h : Heap) :
    ∃ (fresh : Buffer .nat) (a b c : Heap),
      h.alloc 2 0 = (fresh, a) ∧ a.write fresh 0 3 = .ok b ∧
      b.write fresh 1 5 = .ok c ∧ fresh.PreservesOutside h c ∧
      fresh.Contents c #[3, 5] ∧ ¬fresh.Contents c #[0, 0] := by
  obtain ⟨fresh, a, alloc⟩ : ∃ (fresh : Buffer .nat) (a : Heap), h.alloc 2 0 = (fresh, a) :=
    ⟨_, _, rfl⟩
  have initial : fresh.Contents a (Array.replicate 2 0) := by heap_frame
  obtain ⟨b, first, -⟩ := initial.write_exists (index := 0) (by simp) 3
  have once : fresh.Contents b ((Array.replicate 2 0).set 0 3 (by simp)) := by heap_frame
  obtain ⟨c, second, -⟩ := once.write_exists (index := 1) (by simp) 5
  fail_if_success have : fresh.Contents c (Array.replicate 2 0) := by heap_frame
  have updated :
      fresh.Contents c (((Array.replicate 2 0).set 0 3 (by simp)).set 1 5 (by simp)) := by
    clear once initial
    heap_frame
  refine ⟨fresh, a, b, c, alloc, first, second, ?_, updated, ?_⟩
  · heap_frame
  · intro stale
    exact (by decide : (#[3, 5] : Array Nat) ≠ #[0, 0]) (updated.unique stale)

/-- A different object can have the same offsets and a different cell type. -/
theorem differentObject {writer : Buffer .bool} {view : Buffer .nat}
    {h h₁ : Heap} {xs : Array Nat} (observed : view.Contents h xs)
    (ne : view.object ≠ writer.object) (written : h.write writer 1 true = .ok h₁) :
    view.Contents h₁ xs := by
  heap_frame

/-- The frame of a sequence of writes can also be a set of absolute cells. -/
theorem cellFrame {x y : Buffer .nat} {h h₁ h₂ : Heap} {i j : Nat}
    (first : h.write x i 5 = .ok h₁) (second : h₁.write y j 6 = .ok h₂) :
    Heap.PreservesOutside {(x.object, x.offset + i), (y.object, y.offset + j)} h h₂ := by
  heap_frame

/-- A supplied cell frame and direct allocation compose for old contents.
An empty footprint cannot in general frame a new object's failed reads. -/
theorem afterFrame {writer reader : Buffer .nat} {xs : Array Nat} {h finish : Heap}
    (observed : reader.Contents h xs) (before : writer.offset < reader.offset)
    (frame : Heap.PreservesOutside {(writer.object, writer.offset)} h finish) :
    reader.Contents (finish.alloc (τ := .bool) 1 false).2 xs := by
  fail_if_success
    have : Heap.PreservesOutside ∅ finish (finish.alloc (τ := .bool) 1 false).2 := by heap_frame
  heap_frame

/-- Distinct handles alone give no separation. A caller can discharge the
remaining absolute-cell comparison from a domain-specific invariant. -/
theorem remaining {writer view : Buffer .nat} {xs : Array Nat} {h finish : Heap}
    (observed : view.Contents h xs) (_distinct : writer ≠ view)
    (written : h.write writer 0 5 = .ok finish)
    (miss : ∀ j, j < view.length → writer.offset ≠ view.offset + j) :
    view.Contents finish xs := by
  fail_if_success heap_frame
  heap_frame_steps
  by_cases inside : writer.offset - view.offset < view.length
  · have := miss _ inside
    omega
  · omega

/-- Exact prefix effects need no separation. Shape growth alone permits
updates of old cells, so it cannot replace the prefix premise. -/
theorem readOnly {reader : Buffer .nat} {h a b : Heap} {xs : Array Nat}
    (observed : reader.Contents h xs) (growth : h.ShapeExtends a)
    (extension : List.IsPrefix h.objects.toList b.objects.toList) :
    reader.Valid a ∧ reader.Contents b xs := by
  fail_if_success have : reader.Contents a xs := by heap_frame
  refine ⟨observed.valid.mono growth, ?_⟩
  heap_frame

/-- A callee with permission to mutate a slice fits the enclosing interval.
The converse would give it permission to overwrite the rest of the parent. -/
theorem subregion {parent child : Buffer .nat} {h a b : Heap} {start count : Nat}
    (sliced : parent.slice start count = .ok child)
    (small : child.PreservesOutside h a) (large : parent.PreservesOutside a b) :
    parent.PreservesOutside h b := by
  fail_if_success have : child.PreservesOutside a b := by heap_frame
  heap_frame

/-- The original finishing tactic still consumes supplied disjointness in
either orientation and composes calls through their actual intermediate heap. -/
theorem borrowed {writer view : Buffer .nat} {xs : Array Nat} {h a b : Heap}
    (observed : view.Contents h xs) (separate : view.Disjoint writer)
    (one : writer.PreservesOutside h a) (two : writer.PreservesOutside a b) :
    view.Contents b xs ∧ writer.PreservesOutside h b := by
  constructor
  · buffer_frame
  · heap_frame

end Complexity.Language.Examples.FrameAutomation
