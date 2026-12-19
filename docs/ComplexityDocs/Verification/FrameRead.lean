/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.FrameRead

/-!
# Reusing a successful read after a call

Import `Complexity.Language.Heap.FrameRead`. Keep the read from the invariant
and the frame returned by the call. Pass the transported read directly to the
next write rule at the current heap. There is no need to reconstruct the old
array or prove the index bound again.

## One changed cell

With a singleton footprint, compare the writer's absolute location to the
reader's. The views can overlap. For a larger footprint use
`(frame.read_eq ys j outside).trans observed`.
-/

namespace ComplexityDocs.Verification.FrameRead

open Complexity.Language

example {xs ys : Buffer .nat} {i j value : Nat} {initial middle : Heap}
    (frame : Heap.PreservesOutside {(xs.object, xs.offset + i)} initial middle)
    (observed : initial.read ys j = .ok value)
    (different : (xs.object, xs.offset + i) ≠ (ys.object, ys.offset + j)) :
    ∃ finish, middle.write ys j (value + 1) = .ok finish :=
  Heap.write_exists_of_read (frame.read_of_ne observed different) _

/-!
## Two writes in a borrowed region

The writer covers cells 1 and 2. The adjacent reader starts at 3. The wider
reader starts at 2 and overlaps the writer, but its local index 1 still
denotes cell 3. Both calls change the heap.
-/

private def writer : Buffer .nat := ⟨0, 1, 2⟩
private def adjacent : Buffer .nat := ⟨0, 3, 1⟩
private def wider : Buffer .nat := ⟨0, 2, 2⟩
private def store (a b : Nat) : Heap := ⟨#[.buffer .nat #[0, a, b, 7]]⟩

example : (store 8 9).read adjacent 0 = .ok 7 ∧ (store 8 9).read wider 1 = .ok 7 := by
  have first : (store 1 2).write writer 0 8 = .ok (store 8 2) := by rfl
  have second : (store 8 2).write writer 1 9 = .ok (store 8 9) := by rfl
  have frame : writer.PreservesOutside (store 1 2) (store 8 9) :=
    Buffer.PreservesOutside.trans (Buffer.PreservesOutside.write first)
      (Buffer.PreservesOutside.write second)
  have separated : writer.Disjoint adjacent := by
    right
    apply Set.disjoint_left.mpr
    intro i hi hj
    simp only [writer, adjacent, Set.mem_Ico] at hi hj
    omega
  exact ⟨frame.read separated (by rfl), frame.read_of_miss (by rfl) (Or.inr (Or.inr (by decide)))⟩

/-!
## Different local indices can alias

Writer index 1 hits wider index 0. Neither the singleton frame nor the
borrowed frame permits retaining the old value here.
-/

example : Heap.PreservesOutside {(writer.object, writer.offset + 1)} (store 8 2) (store 8 9) ∧
    writer.PreservesOutside (store 8 2) (store 8 9) ∧
    (store 8 2).read wider 0 = .ok 2 ∧ (store 8 9).read wider 0 ≠ .ok 2 := by
  have written : (store 8 2).write writer 1 9 = .ok (store 8 9) := by rfl
  refine ⟨Heap.PreservesOutside.write_singleton written, Buffer.PreservesOutside.write written,
    by rfl, ?_⟩
  have changed : (store 8 9).read wider 0 = .ok 9 := by rfl
  rw [changed]
  intro same
  exact (by decide : (9 : Nat) ≠ 2) (Except.ok.inj same)

end ComplexityDocs.Verification.FrameRead
