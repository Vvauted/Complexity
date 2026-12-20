/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation

/-!
# Publishing a patch through a borrowed view

A worker edits a record and reports its contents. The caller stamps the
record through a second view and accounts for both effects.
-/

namespace Complexity.Language.Examples.PhysicalFrames

/-- The stamp can overwrite a cell touched by the worker. -/
theorem stamp {record header : Buffer .nat} {h middle finish : Heap}
    {edited allowed : Set (Nat × Nat)} {xs : Array Nat} {i version : Nat}
    (patch : Heap.PreservesOutside edited h middle) (region : edited ⊆ allowed)
    (contents : record.Contents middle xs) (index : i < xs.size)
    (same : header.object = record.object) (start : header.offset = record.offset + i)
    (written : middle.write header 0 version = .ok finish)
    (slot : (header.object, header.offset + 0) ∈ allowed) :
    record.Contents finish (xs.set i version index) ∧ Heap.PreservesOutside allowed h finish := by
  constructor
  · heap_frame
  · fail_if_success
      clear region
      have : Heap.PreservesOutside allowed h finish := by heap_frame
    heap_frame

/-- Two supplied patches may overlap before the final write. -/
theorem stampPair {header : Buffer .nat} {h first second finish : Heap}
    {left right : Set (Nat × Nat)} {version : Nat}
    (a : Heap.PreservesOutside left h first) (b : Heap.PreservesOutside right first second)
    (written : second.write header 0 version = .ok finish) :
    Heap.PreservesOutside ((left ∪ right) ∪ {(header.object, header.offset + 0)}) h finish := by
  heap_frame

/-- A later edge reaches the same final heap from an unrelated start.
The connected path needs only the first edge's containment. -/
theorem connectedPath {start middle finish other : Heap} {small large : Set (Nat × Nat)}
    (first : Heap.PreservesOutside small start middle)
    (last : Heap.PreservesOutside large middle finish)
    (_decoy : Heap.PreservesOutside large other finish)
    (bounds : small ⊆ large ∧ large.Nonempty) :
    Heap.PreservesOutside large start finish ∧ large.Nonempty := by
  constructor
  fail_if_success heap_frame
  heap_frame_steps
  guard_target = small ⊆ large
  exact bounds.1
  guard_target = large.Nonempty
  exact bounds.2

/-- A worker edits part of a record inside the caller's writable region. -/
example {h finish : Heap} {edited record allowed : Set (Nat × Nat)}
    (patch : Heap.PreservesOutside edited h finish)
    (localEdit : edited ⊆ record) (writable : record ⊆ allowed) :
    Heap.PreservesOutside allowed h finish := by
  have region := Set.Subset.trans localEdit writable
  heap_frame

end Complexity.Language.Examples.PhysicalFrames
