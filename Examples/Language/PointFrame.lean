/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation

/-!
# Destructive dequeue with a recycling callback

Only the head, its successor and a destination slot are observed. The
successor may wrap around. Recycling can change the vacated slot again.
-/

namespace Complexity.Language.Examples.PointFrame

/-- A queue and its output may occupy disjoint slices of one object. -/
structure Ready (h : Heap) (q dst : Buffer .nat) (front next slot x y old : Nat) : Prop where
  head : h.read q front = .ok x
  tail : h.read q next = .ok y
  available : h.read dst slot = .ok old
  separate : q.Disjoint dst
  distinct : front ≠ next

/-- Clear the head and deliver its old value. Any recycling step that
excludes the two live locations preserves their respective results. -/
theorem dequeue {h : Heap} {q dst : Buffer .nat} {front next slot x y old : Nat}
    (ready : Ready h q dst front next slot x y old) :
    ∃ a b : Heap, h.write q front 0 = .ok a ∧ a.write dst slot x = .ok b ∧
      b.read q front = .ok 0 ∧
      ∀ (c : Heap) (changed : Set (Nat × Nat)), Heap.PreservesOutside changed b c →
        (dst.object, dst.offset + slot) ∉ changed →
        (q.object, q.offset + next) ∉ changed →
        c.read dst slot = .ok x ∧ c.read q next = .ok y := by
  obtain ⟨a, clear⟩ := Heap.write_exists_of_read ready.head 0
  have available : a.read dst slot = .ok old := by
    heap_frame using [ready]
  obtain ⟨b, deliver⟩ := Heap.write_exists_of_read available x
  refine ⟨a, b, clear, deliver, ?_, ?_⟩
  · heap_frame using [ready]
  intro c changed recycle keepDst keepNext
  constructor
  · heap_frame
  · heap_frame using [ready]

-- A wrong value and a destination without separation must both fail.
example {h a : Heap} {q dst : Buffer .nat} {front slot old : Nat}
    (_before : h.read dst slot = .ok old) (clear : h.write q front 0 = .ok a) :
    a.read q front = .ok 0 := by
  fail_if_success have : a.read q front = .ok 1 := by heap_frame
  fail_if_success have : a.read dst slot = .ok old := by heap_frame
  heap_frame

end Complexity.Language.Examples.PointFrame
