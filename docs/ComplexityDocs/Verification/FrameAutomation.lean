/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Automation

/-!
# Framing borrowed buffer observations

[Correctness guide](ComplexityDocs/Verification.html) ·
[Mutable state](ComplexityDocs/Verification/State.html)

Import `Complexity.Language.Heap.Automation`. Use `heap_frame` after introducing the
effects from a source contract. It follows the final heap backwards, including
through intermediate calls. An assumption about the handle alone says nothing
about its current array.

* `Buffer.Contents` asks for an unchanged array or an explicit `Array.set`.
* `Buffer.Disjoint` asks whether two views share any cell. Different object
  identifiers suffice. On the same object the half-open intervals must be
  disjoint. Empty intervals and adjacent endpoints are allowed.
* `Buffer.PreservesOutside` permits writes inside a view and preserves the
  contents of previously observed disjoint views.
* `Heap.PreservesOutside` also preserves failed reads outside a set of
  absolute cells. Even allocation can change a failed read at a fresh object.
  Use the borrowed-view frame for that case.

The existing `buffer_frame` continues to use supplied separation and borrowed
frames only. Neither tactic executes a program or chooses callee contracts.
Use the tactics on individual goals after splitting conjunctions.

## Follow actual heap changes

An allocation equation has the form supplied by `Buffer.allocM_spec`. The two
inputs can alias. The fresh identifier lies beyond both inputs, since each
contents proof implies that its object existed before allocation.
-/

namespace ComplexityDocs.Verification.FrameAutomation

open Complexity.Language

example {x y fresh : Buffer .nat} {xs ys : Array Nat} {before allocated finish : Heap}
    (hx : x.Contents before xs) (hy : y.Contents before ys)
    (alloc : before.alloc 8 0 = (fresh, allocated))
    (write : allocated.write fresh 3 42 = .ok finish) :
    x.Contents finish xs ∧ y.Contents finish ys := by
  constructor <;> heap_frame

/-!
## Use the actual cell

Here a write to the first cell of a parent leaves its tail unchanged. The
parent and its tail can overlap. A whole-view disjointness proof would demand
more than this particular write requires.
-/

example {parent tail : Buffer .nat} {n : Nat} {h finish : Heap} {xs : Array Nat}
    (sliced : parent.slice 1 n = .ok tail) (observed : tail.Contents h xs)
    (written : h.write parent 0 7 = .ok finish) :
    tail.Contents finish xs := by
  heap_frame

/-!
When a write hits the observed view, state the actual update. Here the
write at parent index one reaches the first cell of the tail.
-/

example {parent tail : Buffer .nat} {n : Nat} {h finish : Heap} {xs : Array Nat}
    (sliced : parent.slice 1 n = .ok tail) (observed : tail.Contents h xs)
    (nonempty : 0 < xs.size) (written : h.write parent 1 7 = .ok finish) :
    tail.Contents finish (xs.set 0 7 nonempty) := by
  fail_if_success have : tail.Contents finish xs := by heap_frame
  heap_frame

/-!
## Inspect an unresolved obligation

`heap_frame` fails if it cannot close the goal. `heap_frame_steps` leaves
premises for the selected steps. Here the missing fact is separation from the
callee's entire permitted region. Supply it from the algorithm's invariant.
-/

example {x y : Buffer .nat} {h finish : Heap} {xs : Array Nat} {inputs : List (Buffer .nat)}
    (observed : x.Contents h xs) (call : y.PreservesOutside h finish)
    (member : x ∈ inputs) (invariant : ∀ z ∈ inputs, y.Disjoint z) :
    x.Contents finish xs := by
  fail_if_success heap_frame
  heap_frame_steps
  exact invariant x member

/-!
## Combine the physical effects of two calls

The first call returns the heap `middle` used by the second. Their sets of
permitted writes may overlap. Each must fit inside the caller's `allowed` set.
If the bounds are packaged together, select them with `using`.
-/

section

variable {a b allowed : Set (Nat × Nat)} {start middle finish : Heap}

example (first : Heap.PreservesOutside a start middle)
    (second : Heap.PreservesOutside b middle finish)
    (bounds : a ⊆ allowed ∧ b ⊆ allowed) :
    Heap.PreservesOutside allowed start finish := by
  heap_frame using [bounds]

/-!
Here only the first inclusion is directly available. `heap_frame_steps`
leaves `b ⊆ allowed`. Apply the caller's invariant to the second region.
-/

example {regions : Set (Set (Nat × Nat))}
    (first : Heap.PreservesOutside a start middle)
    (second : Heap.PreservesOutside b middle finish)
    (ha : a ⊆ allowed) (hb : b ∈ regions) (covers : ∀ s ∈ regions, s ⊆ allowed) :
    Heap.PreservesOutside allowed start finish := by
  fail_if_success heap_frame
  heap_frame_steps
  exact covers b hb

end

/-!
The [checked examples](##Examples.Language.FrameAutomation) also cover
multiple writes through slices, updates through an alias and cell footprints.
The tactic uses local effects and linear natural-number arithmetic. Array
identities, arbitrary set membership and the choice of allowed footprint
remain proof obligations for the caller.
-/

end ComplexityDocs.Verification.FrameAutomation
