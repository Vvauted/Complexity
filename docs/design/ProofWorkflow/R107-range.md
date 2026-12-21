# R107 · Range update effects by successful source induction

## Contract and implementation plan

Prove `chmin_frame` for the existing `Beats.chmin`. Its only premise
is a successful equation on the actual arguments and heap. The result
is `Heap.PreservesOutside (subtreeCells t p) e f`, including shape
and equality of all outside read outcomes. A cell is in the set if a
column of `t` covers it at some valid local index below `p`, including
`p` itself. The cell's coordinates are the object and absolute offset.
A numerical descendant beyond the column's length cannot authorize a
store into an adjacent slice.

Apply native induction on success. Route preserves its heap by
`route_eval`. The two pushes precede the left recursive call. The
right recursive hypothesis starts on the left output heap. Compose
both hypotheses and the final pull on those exact intermediate heaps.
Use `Below.trans` to include each child footprint in its parent's.
The left child of index zero coincides with the parent. That case
needs reflexivity, so no root positivity premise is required.

The planned shared proofs are one inclusion lemma for child footprints
and one store lemma recovering the valid local index from the actual
write. The nonrecursive helpers need frame facts for their own writes.
All three pull exits write the same columns, with different payloads.
Their proof should be shared across the generated handlers.

Project to `OutsideTree` under `Separate t` using the four old reads.
Same-column equality of absolute cells implies equality of local
indices. For distinct columns, disjointness of slices suffices even
when the object is identical. Check a packed layout and a shifted
overlap that changes an outside row. Check a fault, a different final
heap and a missing separation proof without masking elaboration errors.

## Scope

The earlier private range proof supplied a length allowance and
manually proved smaller allowances for both recursive inputs. This
client should need neither. `Rep.visit` separately proves termination,
correct statistics and the visit-sensitive charge from its stronger
mathematical preconditions. No existing theorem or example needs to
change. A frame on a single successful execution cannot justify a
launch at a chosen width.

## Implementation and first checks

[SegmentBeats/Induction.lean](../../../Examples/Language/SegmentBeats/Induction.lean)
uses three generated eliminators. The one exit of `lower` supplies
two stores. All three `pull` exits discharge the same four-store
lemma by matching the actual write equations, irrespective of payload.
No helper requires a width bound or a preconstructed execution witness.
The route equation identifies its two heaps by injectivity of `Part.some`.

The `chmin` motive is the absolute-cell frame. Destructuring `Views`
and reducing the four projections before induction gives Lean variable
indices. In the split case the resulting two IHs fit `PreservesOutside.trans`
directly after widening the allowed cells. There is no case dispatch
on the route number in this proof, no manual recursive premise and no
length allowance. The author still identifies the relevant observations
by position in the generated telescopes, proves the two ancestry facts,
and supplies the geometry of the four columns. The helper lemmas operate
on successful equations and individual writes. They introduce no path
type. The existing representation, termination and charge proofs remain
separate and unchanged.

The first WSL stdin probe reported `Unknown constant` for each of
`Beats.lower.induct_eval`, `Beats.pull.induct_eval` and
`Beats.chmin.induct_eval`. With the coordinator's temporary name aliases
in the probe only, Lean generated all three signatures. Two application
errors concerned variable indices and implicit heap arguments. Reducing
the record projections and using `apply pull_stores` before `assumption`
resolved them. No limits were changed.

The packed layout puts four adjacent slices on object zero. In particular
the second column at index zero retains its exact read outcome. Its
absolute cell also equals the first column's would-be index four, a
descendant of one beyond that slice. Shifting the second column into
the first produces a checked successful cut at index one that changes
the second field at index zero from five to three. The frame still holds
and `OutsideTree` is false. Separate proofs exclude a successful equation
with a different final heap and a successful result at a faulting call.
These are propositions about source equations, so elaboration failures
cannot make the negative controls pass.

The independent positive witness `packed_split` evaluates a two-leaf
source call using the generated body equations and `source_eval`.
It starts with leaf maxima and sums of five and four. Both pushes
execute, the left child changes the pair to three and four, then the
right child changes it to three and three. The pull returns six and
sets the parent multiplicity to two. These concrete equations are
test inputs to the frame theorem. They are not needed in its proof.
`stale_right` uses the row projection to exclude that same child
post-state from the old input heap. A call at row three must preserve
row two, whose old maximum would still be five.

## Validation status

The complete private WSL check with the probe-only aliases exited zero
under `LEAN_NUM_THREADS=2` and `flock /tmp/ci107-2 lake env lean -j2 --stdin`.
The six axiom reports for `Beats.chmin.induct_eval`, `chmin_frame`,
`chmin_outside`, `packed_split`, `stale_right` and `shifted_cut` each
listed only `propext`, `Classical.choice` and `Quot.sound`.

In the separate alias-free stdin check the imported declarations still
gave `Unknown constant` for the three generated names at lines 43, 58
and 73, and for the report at line 251. That run exited one and its
dependent reports are invalid. The source file contains no lookup
workaround. The coordinator's build with the permanent frontend and
refreshed program declarations is the outstanding integration check.

Follow-up — [the integration build](R107.md#integration) passed
using the rebuilt producer and no temporary aliases.
