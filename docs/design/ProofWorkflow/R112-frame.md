# R112 Array observations through a sequence of writes

## Interface

`Array.WriteEffect a b u` in [WriteEffect](../../../Complexity/Data/Array/WriteEffect.lean)
records equal sizes and the transformed value at each valid address.
`trans` requires the same intermediate array. `thenSet` keeps the last
write at an alias. `scatter` describes the actual left fold of writes
of a common value, even for duplicate keys. `read` requires a bound.
`frame` requires the identity update at the observed address and `preserves`
transports an indexed invariant across the whole effect.

## Integration

* [Path](../../../Examples/Language/SuffixAutomaton/Representation/Path.lean)
  derives one ordered effect from the six writes in `clone`. The path
  proof uses its restriction below the new rows, excluding the target
  link. The order matters if a target aliases the copy.
* [Fields](../../../Examples/Language/SuffixAutomaton/Representation/Fields.lean)
  replaces separate inductions on scan length with one scatter effect.
  The clone projections reuse the ordered effect. Redirects share a
  single row observation across the old, fresh and copied cases. The
  copied arcs come from the post-installation table. These facts feed
  `writes`, `Realized.after`, `reachable` and `compiledFromZero`.
* [Storage](../../../Examples/Language/SuffixAutomaton/Representation/Storage.lean)
  independently consumes the same effect to preserve the unused zero
  suffix and the value bound. The split case checks the footprint and
  payload ranges together, replacing six transfers through intermediate
  storage invariants.

The layout proof still supplies the binary column bound, the relation
between path length and target separation, spare cells, capacity and
the bounds of copied values. The effect is about concrete arrays.
Connection to a buffer, machine width and execution costs stays in the
existing downstream proofs.

## Checks

Slot 2 in WSL checked the library alone, then the four Windows sources
together over stdin with the pinned `Machine.Trace` import and default
limits. The final run exited 0. The six library rules and eight client
checks (including `Storage.after` and all three split projections) used
only standard axioms. The coordinator reported a successful shared build
through `compiledFromZero` in `r112-pair1.log`. A subsequent read-only
comparison found the four Lean sources identical in Windows and WSL
after normalizing line endings.

Two private `fail_if_success` checks rejected using `j ≠ k` to frame
the written cell `j` and composing with a write on an unrelated array.
Writing 3 then 8 at one valid index returned 8. A guarded write of 3
to index 0 of the empty array left the default read at 0.

The following private counterexamples used zero-filled arrays.

| Missing premise | Concrete mutation | Observation that fails |
| --- | --- | --- |
| Binary column | `paint a 2 9 [0]` on five cells | Row 1 no longer has length zero |
| Fresh row excluded from redirects | `splitTable a 1 2 0 1 1 [] [2]` on 16 cells | Row 2's arc 0 is no longer empty |
| Clone source below the fresh rows | `clone a 2 1 3` on 16 cells | Row 3's link differs from the copied link |
