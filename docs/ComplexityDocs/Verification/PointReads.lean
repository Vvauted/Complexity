/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation

/-!
# Following a single read through heap effects

[Framing buffer observations](ComplexityDocs/Verification/FrameAutomation.html)

Use `heap_frame` when the goal starts with a read on the final heap. A successful
write gives the value at its own index. For a miss, the tactic looks for the
same read on the preceding heap. You can stop at an earlier read expression
without knowing its result when each step is a write with a proved miss or
an absolute frame excluding that location. Distinct handles can overlap.

## Which write supplies the value?

The last store changes a neighbor. The preceding store supplies the answer,
regardless of the initial value. The heap endpoints determine the order.
No array contents or separate bound for the written index is needed.
-/

namespace ComplexityDocs.Verification.PointReads

open Complexity.Language

variable {start middle finish : Heap} {v w : Buffer .nat} {i j x : Nat}

example (neighbor : middle.write v (i + 1) 7 = .ok finish)
    (hit : start.write v i x = .ok middle) : finish.read v i = .ok x := by
  heap_frame

/-!
## Read through a shifted view

Two indices can denote the same cell. Supply the object equality and compare
offsets plus indices. A successful store through `w` only checks that handle.
For a hit through `v`, prove its validity before the store and its index bound.

Use `heap_frame using [facts, more]` to expose proofs and the immediate proof
fields of explicitly supplied records in `Prop`. For nested records, pass the
inner proof explicitly. Ordinary local hypotheses remain available.
-/

private structure AliasFacts (start : Heap) (v w : Buffer .nat) (i j : Nat) : Prop where
  valid : v.Valid start
  bound : i < v.length
  objectEq : w.object = v.object
  position : w.offset + j = v.offset + i

example {other : Buffer .nat} (facts : AliasFacts start v w i j)
    (more : v.Disjoint other ∧ middle.write other 0 7 = .ok finish)
    (store : start.write w j x = .ok middle) : finish.read v i = .ok x := by
  fail_if_success heap_frame using [more]
  heap_frame using [facts, more]

/-!
## Choose the observation a frame preserves

A borrowed region may overlap the view. Here the observed cell lies before
the region. A borrowed frame can allow allocation, so it transports a prior
success. An absolute frame preserves even errors outside its footprint.
-/

example (effect : w.PreservesOutside start finish)
    (before : start.read v i = .ok x) (outside : v.offset + i < w.offset) :
    finish.read v i = .ok x := by
  heap_frame

example {cells : Set (Nat × Nat)} (effect : Heap.PreservesOutside cells start finish)
    (outside : (v.object, v.offset + i) ∉ cells) :
    finish.read v i = start.read v i := by
  heap_frame

/-!
For a borrowed frame, rewrite an earlier successful read on the right first.
Without that success the frame alone cannot justify equality of arbitrary
read outcomes.
-/

example (effect : w.PreservesOutside start finish) (sep : w.Disjoint v)
    (before : start.read v i = .ok x) : finish.read v i = start.read v i := by
  fail_if_success (clear before; heap_frame)
  rw [before]
  heap_frame

/-!
## Use the cell kind directly

A Boolean store preserves a natural-number read, including a failed read.
`heap_frame` applies `Heap.read_write_of_type_ne` without needing a separate
proof of disjointness. For abstract cell kinds, supply a local inequality
in either direction. To recover a particular value, also supply the earlier
successful read.
-/

example {flags : Buffer .bool} (store : start.write flags j true = .ok finish) :
    finish.read v i = start.read v i := by
  heap_frame

example {τ σ : CellTy} {dst : Buffer τ} {src : Buffer σ}
    {value : CellValue τ} {old : CellValue σ}
    (store : start.write dst j value = .ok finish) (different : σ ≠ τ)
    (before : start.read src i = .ok old) : finish.read src i = .ok old := by
  fail_if_success (clear different; heap_frame)
  fail_if_success (clear before; heap_frame)
  heap_frame

/-!
## Mix a preserved read with a possible update

A Boolean store leaves the earlier Nat read intact. The next store might
reach the reader through another view. The result keeps that choice open
by comparing physical addresses.
-/

example {flags : Buffer .bool} {old : Nat} (before : start.read v i = .ok old)
    (mark : start.write flags 0 true = .ok middle)
    (store : middle.write w j x = .ok finish) :
    finish.read v i = .ok
      (if (w.object, w.offset + j) = (v.object, v.offset + i) then x else old) := by
  fail_if_success (clear mark; heap_frame)
  heap_frame

/-!
A helper can also run after the update. Its frame must exclude the reader.
-/

example {scratch : Buffer .nat} {old : Nat} (before : start.read v i = .ok old)
    (store : start.write w j x = .ok middle)
    (effect : scratch.PreservesOutside middle finish) (sep : scratch.Disjoint v) :
    finish.read v i = .ok
      (if (w.object, w.offset + j) = (v.object, v.offset + i) then x else old) := by
  fail_if_success (clear sep; heap_frame)
  heap_frame

end ComplexityDocs.Verification.PointReads
