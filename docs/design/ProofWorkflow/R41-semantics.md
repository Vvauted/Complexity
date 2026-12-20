# R41 lookup semantics

## Design and prior evidence

Reuse the archived history at each actual call boundary. It already supplies
the trace, inorder equality, representation, link frame, encoded return and
resumed machine state. Search already proves the selected root on hits.
This assignment concentrates on proof reuse, heap frames and call composition
within the 25/25/20/15/10/5 reference allocation. No new execution or cost
model is needed.

## Proof and obligations

`Complete.answers history ordered` gives `Answers history`. The proof
transports order and optional input validity across boundaries, relates
the last visited identifier to the new root on hits and misses, separates
the empty sentinel from key zero, and proves both directions of membership.
A successful key read and the placed object's fitting interval bound the
identifier itself. This justifies exact decoding without another capacity
premise. The halted state's key read uses the resumed heap representation.

The caller supplies initial strict order. For whole-column persistence,
`keys_contents` takes both key/link separations and the original contents.
One induction transports that observation by the existing frame and
projects the whole placed array at every entry. Unused slots need this
separation. The history alone gives node observations. Numbering, launch,
finite query selection and resource integration remain with the other
assignments.

## Failures and checks

An overescaped WSL invocation created a misplaced scratch copy. Quoting was
corrected and the user retained cleanup. Direct definitional conversion of
the optional root failed, and splitting an indexed tree lost the connection
to its representation. Two small tree lemmas resolved both failures.
Locked pinned Lean compilation of `Semantics.lean` passed without warnings.
The shared Examples path shadowed a scratch import, so a separate locked
stdin elaboration checked the same source with an appended axiom query.
`answers` uses only `propext`, `Classical.choice` and `Quot.sound`.
No full build was run.
