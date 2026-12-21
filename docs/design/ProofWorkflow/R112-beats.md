# R112 · Share the successful children of a range update

## Design

Keep the existing height argument and `Visit` witness. Fold it once,
returning the exact source call and an observation chosen by the client.
For source correctness choose the trivial observation. For measurement
choose a returning body conditional on word safety. Each recursive step
must receive both child successes together with their observations, so
the charge can use the left output heap as the right input without proving
either success again. Preserve the visit-sensitive toll and depth.

Use the certified source eliminator for the frame in the representation
proof. Publish the measured observation at the existing arena entry and
keep the same `Initial.run` statement, including the potential bound.
Check aliasing, mismatched child heaps, domain and capacity failures.

## Baseline and integration

The previous measurement did its own induction and selected `Visit.eval`
at both recursive calls. A hand-written fold worked for the source
projection, but repeated all three constructor signatures. Its split
observer used the exact two `CallEvidence` arguments in place of child
visits and received two observation hypotheses. This is the baseline
interface for deriving the dependent fold from the existing recursor.

[`Visit.fold`](../../../Examples/Language/SegmentBeats/Machine/Source.lean)
now uses `certified_fold%`. The three source proofs establish the actual
call from the reads, decisions and reached helper equations. The split
uses the supplied child certificates on `h₂ → h₃` and `h₃ → h₄`.
`Visit.eval` selects a trivial observation. In
[`Visit.certified`](../../../Examples/Language/SegmentBeats/Execution.lean)
the observation is the measured body. Its recursive offers pair the
observations with `CallEvidence.success`, with no child visit in scope.
Only the index and interval bounds vary by child. Keeping the invariant
width facts outside the motive resolved a default heartbeat timeout
in the initial cost proof.

`Visit.executeAt` obtains both projections from one fold and passes the
measured body and exact contract to `ram_execute`. The arena rule uses
`execute_certified`. The existing `Rep.calls` uses this very outcome's
heap and data as the next entry. The toll, launch overhead, depth,
potential argument and `Initial.run` statement are unchanged.

## Remaining obligations and controls

The [frame proof](../../../Examples/Language/SegmentBeats/Induction.lean)
uses `Beats.chmin.induct_cert`. It applies the route contract at the
actual input and uses the stores from both pushes and the join.
`stale_right` rules out a certificate starting on the old heap because
it would change the left sibling. `cut_needs_entry` refutes an exact
postcondition extended to all heaps. The same arguments that cut five
to three return two on another heap. The shifted slices also show
that the physical frame alone cannot preserve every outside row.

The height argument still constructs the visit and uses its source
projection for sibling frames. The fold does not remove this domain
proof, the helper safety witnesses, the local arithmetic for the
midpoint, or the two distinct projections used by separate clients.
Existing controls cover [omitted calls and swapped child budgets](../../../Examples/Language/SegmentBeats/Machine/VisitBudget.lean),
[overflow](../../../Examples/Language/SegmentBeats/Machine/Checks.lean)
and [insufficient stack capacity](../../../Examples/Language/SegmentBeats/Sequence.lean).

## Validation

Two alias-free WSL stdin checks under lock 2 exited zero. The first
covered the new source, cost, frame and rejection proofs. The second
also included the bridge, sequence and initial source files through
`Initial.run`. Both used the existing `Run` abbreviation directly,
leaving the independent symbolic `layer` and `layer_le` comparison
to the coordinator's module builds. The reports for `Visit.fold`,
`Visit.evidence`, `Visit.certified`, `Visit.measured`, `Visit.executeAt`,
`chmin_frame`, `stale_right`, `cut_needs_entry`, `Rep.visit`, `Rep.calls`
and `Initial.run` listed only `propext`, `Classical.choice`, `Quot.sound`.

The coordinator reported the full module build through `Initial.run`
passed in `r112-pair1.log`. A recursive comparison of the SegmentBeats
source directories found no differences after normalizing line endings.
Only this engineering note was local to the Windows checkout.
