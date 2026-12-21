# R110 · Use the source frame inside the representation proof

## Plan

Move the existing `OutsideTree` definition unchanged to the frame
module. It needs only storage. The bridge can then import that module
and keep its existing tree import. The public name, parameters and
body of the predicate stay unchanged.

Use a private height induction for the existing visit, depth and new
representation. At each child, obtain the outside-row theorem from
the child's exact `Visit.eval` and `Separate t`. Preserve the opposite
subtree using the existing sibling proof. Transport just the parent
row through the two pushes and both calls before the join. Recover
the public outside-row conjunct once from the completed visit.

Check the original signature, actual intermediate heaps, the packed
and overlapping slices, and the stale-heap rejection in a single WSL
stdin probe. Leave downstream builds to the coordinator.

## Implementation

[Induction](../../../Examples/Language/SegmentBeats/Induction.lean)
imports storage and the source equations directly. The existing
`OutsideTree` definition now lives beside its projection theorem.
[Bridge](../../../Examples/Language/SegmentBeats/Bridge.lean)
imports the frame and the representation tree. The proof dependency
runs from a constructed visit through `Visit.eval` to `chmin_outside`.
The proof of the latter uses successful source induction and has no
dependency on the visit construction.

The private `Rep.buildVisit` keeps the original strong induction,
interval arithmetic, strict second test, key bounds and visit accounting.
After pushes on `e → m → n`, the left visit supplies an equation on
`n → j`. Its frame moves the right representation to `j`. The right
visit then supplies the frame on `j → k'` for the left result. The
parent needs one row at `k'` before joining. The two push facts carry
that row to `n` and the same two child frames carry it to `k'`.
Positivity excludes the parent from either child and supports
`siblings`. Column separation remains an explicit argument.

The recursive result no longer carries `OutsideTree`. This removes the
skip and cut frame proofs, the two child-to-parent inclusions in the
bridge, the arbitrary-row transport helper, `keep`, and the matching
post-join row argument. The public `Rep.visit` returns the original
conjunction using `chmin_outside sep run.eval` on the same visit. No
second visit is constructed. Existing push and pull contracts still
provide one-row framing and the existing visit witness still carries
the arithmetic and cost facts used by the resource proofs.

## Private verification

The WSL probe used two Lean threads and the assigned lock
`flock /tmp/ci107-2 lake env lean -j2 --stdin`. It concatenated the
two local module bodies with their prerequisite imports and checked
an extra application of `r.visit sep hp idx fit pos` against the
original public signature. The first probe misplaced an import after
the module comment and stopped before elaboration. Moving the imports
to the head of the scratch input fixed that error.

With temporary lookup aliases in stdin only, the complete check
exited zero, including the R107 controls. All eight axiom reports
listed only `propext`, `Classical.choice` and `Quot.sound`. These
covered the generated `chmin` principle, both frame statements, the
split execution, stale right call, shifted cut, private construction
and public `Rep.visit`.

The complete alias-free rerun also exited zero with identical axiom
reports. This resolves the earlier name lookup gap for the imported
SegmentBeats program in this WSL checkout. After inspection the six
temporary print commands were removed from the example. The other
two were scratch-only. No further probe was run for that deletion.
Separate-module recompilation and downstream checks belong to the
coordinator.
