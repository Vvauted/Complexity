# R107 · A splay frame from one successful call

## Design

Use the original [splay declaration](../../../Examples/Language/Splay/Program.lean)
including both rotations, two-edge descent and early returns. The
[client](../../../Examples/Language/Splay/Induction.lean) asks what a
caller can retain when it knows the actual successful equation but has
no represented input tree. The coordinator owns the generating frontend
and builds. This client supplies only the footprint, its proof and checks.

The motive is `Heap.PreservesOutside (childCells left right) initial finish`.
A member is an object and an absolute offset reached through an in-bounds
index of either link view. The relation preserves existing object shapes
and all read outcomes outside this set, including errors. Both writable
views may overlap. A caller can project `splay_contents` for a borrowed
view of either scalar type by providing its original contents and
disjointness from each link view. Disjoint slices can share an object.

## Proof work

* `induction success using Implementation.splay.induct_eval` handles
  fourteen return paths. Four leave the heap alone. Two call one rotation
  without recursion. The four possible grandchild descents each give
  two continuations with one or two rotations. In each recursive case
  the hypothesis ends at the heap where the first link is reattached.
  For example, a nonempty left-right descent then rotates the child left,
  writes the resulting root into the parent's left link and rotates
  the parent right. Each operation consumes the preceding output heap.
* The author supplies two private store lemmas. They use
  `Heap.write_bounds` on each successful write to place its absolute
  destination in the chosen footprint. Two private rotation lemmas use
  the helpers' generated principles to compose the two writes in opposite
  orders. The main proof uses these statements and frame transitivity
  via Lean's `grind` with splitting disabled. No helper body is reopened
  in a recursive case.
* The existing mathematical descent proof splits comparisons, identifies
  the appropriate grandchildren and provides hypotheses over trees.
  This client needs none of that dispatch, a separate path type or
  per-path heap names. The four local lemmas contain no search cases.
  The wider footprint permits changes to any link in either view.
  The sharper tree-specific frame in `AccessResult`, search correctness,
  rotation trace, amortized bounds and termination still require their own
  arguments. A successful call supplies neither a word-width guarantee
  nor a cost bound.

## Checks

The stale-heap control asks Lean to compose the recursive frame with
a store starting at the original heap. `fail_if_success` guards that
application and the store at the returned heap typechecks. For a semantic
counterexample, `splay_alias_changes_key` runs the source with the key
view also used as the left links. A query for 0 at root 2 returns
node 1 and changes the key read at index 2 from 1 to 0. The proof
uses the existing rotation contract and source replay. This disproves
unconditional key preservation even with a successful result.

The first cold probe reported `Unknown constant` for
`Implementation.rotateRight.induct_eval` and
`Implementation.splay.induct_eval`. A scratch-only lookup alias for each
of the three functions allowed ordinary theorem generation and kernel
checking. No alias is installed by the client.

The locked WSL stdin probe used `LEAN_NUM_THREADS=2` and
`flock /tmp/ci107-1 lake env lean -j2 --stdin` from
`~/complexity-loop-night`. With scratch aliases it exited 0 without
Lean warnings. The generated splay principle, frame, contents theorem
and alias counterexample each reported only `propext`,
`Classical.choice` and `Quot.sound`.

The separate run without scratch aliases exited 1. Lean reported
`error(lean.unknownIdentifier): Unknown constant` for all three names
under `Complexity.Language.Examples.Splay.Implementation`
(`rotateRight.induct_eval`, `rotateLeft.induct_eval`, `splay.induct_eval`).
Only the successful run counts for the axiom check. Cold lookup after
rebuilding the program with the permanent frontend and downstream
builds remain with the coordinator.

Follow-up — [the integration build](R107.md#integration) passed
using the rebuilt producer and no temporary aliases.
