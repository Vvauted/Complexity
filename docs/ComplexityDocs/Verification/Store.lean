/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.Store
import Complexity.Language.Verification.Path
import Complexity.Language.Heap.Automation

/-!
# Write through the current view

`heap_write h.write xs i v as next written updated` names the actual
next heap, the successful write equation and the updated contents of
`xs`. Supply the initial contents and a bound on the index. Use the new
heap for the next write. The tactic records the cell change so a later
write can recover a different view when it needs it.

Disjoint views keep their old values across a write. An overlapping
view can change. In the second example, `Buffer.afterStore` compares
object and absolute index to determine which bit changed.
-/

namespace ComplexityDocs.Verification.Store

open Complexity.Language

/-- Write to two disjoint slices, then replace the first value. The
second write preserves the first slice and the last preserves the second. -/
theorem returnToFirst {h : Heap} {x y : Buffer .nat} {a b : Array Nat}
    {i j u v z : Nat} (left : x.Contents h a) (right : y.Contents h b)
    (hi : i < a.size) (hj : j < b.size) (apart : x.Disjoint y) :
    ∃ h₁ h₂ h₃, h.write x i u = .ok h₁ ∧ h₁.write y j v = .ok h₂ ∧
      h₂.write x i z = .ok h₃ ∧ x.Contents h₃ (a.set i z hi) ∧
      y.Contents h₃ (b.set j v hj) := by
  heap_write h.write x i u as h₁ first current
  heap_write h₁.write y j v as h₂ second kept
  fail_if_success have : x.Contents h₂ a := by heap_frame
  heap_write h₂.write x i z as h₃ third result
  refine ⟨h₁, h₂, h₃, first, second, third, by simpa using result, ?_⟩
  heap_frame

/-- The first write hits cell zero of a shifted view. The second
write uses that view and must preserve the new bit at zero. -/
theorem shifted {h : Heap} {base view : Buffer .bool} {a b : Array Bool}
    (left : base.Contents h a) (right : view.Contents h b)
    (same : base.object = view.object) (offset : view.offset = base.offset + 1)
    (room : 1 < base.length) (two : 1 < b.size) :
    ∃ mid last, h.write base 1 true = .ok mid ∧ mid.write view 1 false = .ok last ∧
      last.read view 0 = .ok true ∧ last.read view 1 = .ok false := by
  fail_if_success heap_write h.write base a.size true as bad outside invalid
  heap_write h.write base 1 true as mid first current
  fail_if_success have : view.Contents mid b := by heap_frame
  fail_if_success heap_write mid.write view 1 (0 : Nat) as bad wrong invalid
  fail_if_success
    clear right
    heap_write mid.write view 1 false as bad missing invalid
  fail_if_success
    clear two
    heap_write mid.write view 1 false as bad outside invalid
  heap_write mid.write view 1 false as last second result
  refine ⟨mid, last, first, second, ?_, ?_⟩
  · have zero := result.read (index := 0) (by
      rw [Array.size_set, Buffer.size_afterStore]
      omega)
    simpa [Buffer.afterStore, Array.getElem_set, same, offset] using zero
  · simpa using result.read (index := 1) (by rwa [Array.size_set, Buffer.size_afterStore])

/-!
## Let the source path choose the operation

The program writes a Boolean argument and returns the bit read back
from the same cell. The postcondition ties the return to the actual
store and to the entire updated array.
-/

variable {signatures : List Signature} (program : Program signatures)
    {xs : Buffer .bool} {h : Heap} {i : Nat} {bit : Bool}

/-- The buffer, index and value all come from the entry environment. -/
def writeAndRead : Stmt signatures [.buffer .bool, .nat, .bool] .bool :=
  .seq (.write (.var .here) (.var (.there .here)) (.var (.there (.there .here))))
    (.read (.var .here) (.var (.there .here)) (.ret (.var .here)))

/-- The generated store supplies both the final heap and the updated snapshot. -/
theorem readBack {a : Array Bool} (seen : xs.Contents h a) (bound : i < a.size) :
    TotalWP program writeAndRead (fun _ => False)
      (fun value state => value = bit ∧ h.write xs i bit = .ok state.heap ∧
        xs.Contents state.heap (a.setIfInBounds i bit))
      ⟨Env.cons xs (Env.cons i (Env.cons bit Env.empty)), h⟩ := by
  source_path +access
  refine ⟨rfl, by assumption, ?_⟩
  rw [Array.setIfInBounds_def, dif_pos bound]
  assumption

-- The sequence opens before the two input facts are exposed. At the store
-- each fact is necessary. Once both are available, resume on the same goal.
example {a : Array Bool} (input : xs.Contents h a ∧ i < a.size) :
    TotalWP program writeAndRead (fun _ => False)
      (fun value state => value = bit ∧ h.write xs i bit = .ok state.heap)
      ⟨Env.cons xs (Env.cons i (Env.cons bit Env.empty)), h⟩ := by
  source_path +access
  fail_if_success source_path +access
  obtain ⟨seen, bound⟩ := input
  fail_if_success source_path +reads
  fail_if_success (clear seen; source_path +access)
  fail_if_success (clear bound; source_path +access)
  source_path +access
  exact ⟨rfl, by assumption⟩

-- A supplied store determines the exact final heap without an array snapshot.
example {finish : Heap} (written : h.write xs i bit = .ok finish) :
    TotalWP program writeAndRead (fun _ => False)
      (fun value state => value = bit ∧ state.heap = finish)
      ⟨Env.cons xs (Env.cons i (Env.cons bit Env.empty)), h⟩ := by
  source_path +access using [Heap.read_write written]
  exact ⟨rfl, rfl⟩

end ComplexityDocs.Verification.Store
