# R33 replay of SegmentBeats

## Design and scope

This is a known historical client of the compiled range-cap operation, selected
after the series API froze. It is not a blind generalization trial. The replay
owns the new example and this note only. The library authors own the series,
composition and space rules. The archived algorithm stays unchanged.

The planning reference allocates 25% to arrays and heap frames, 25% to sharing
proofs, 20% to calls, 15% to iteration and recursion, 10% to resource bounds
and 5% to diagnostics and docs. This replay emphasizes sharing, calls and
cumulative space because the representation and recursive descent already have
proofs. These percentages are priorities, not measured time.

Use the logical array as the model, a cut as the request and the post-cap root
total as the typed reply. Keep the original nine premises including the initial
representation. Reuse the rooted arguments, visit and execution once locally.
Scale twice the distinct-count potential by the compiler toll, charging
`toll * (1 + 8*h) + price 0` per request. Require both historical time bounds,
final representation and cursor, source erasure, peak admitted frames and the
cardinality of the actual union. Exclude the external driver and input preparation.

## Result and proof accounting

`Rep.capCall` uses `Rep.visit` and `Visit.executeAt` at the current
`Session.State`. The trace depth is bounded by h. The launch depth is exactly
h + 1. The returned heap equality transports the tree representation, and the
returned cursor equality preserves the initial cursor. The next placement and
private words come from the execution. The proof combines `price_affine` with
`step_bound` before packaging the call. No charge is assumed for a visit.

`Rep.series` invokes `run_amortized` once. Its actual run supplies
`Run.source`, `heapAccesses_below` and `heapAccesses_card_le`. The interval
ends at `storage limit h` using at most h + 2 admitted frames. The union
counts distinct touched words across all calls, including scratch. It excludes
an initial seed and says nothing about peak live storage. Empty schedules
use the generic empty run. The logarithmic estimate uses `potential_le`
directly on the initial model. There is no invocation of `Rep.calls`,
`Rep.sequence`, `telescope` or `visits_log`.

Counts below include statements and bodies, excluding comments, blank lines,
imports, shared definitions through `sums`, negative checks and audits.

| Sequence.lean | Lines | SegmentBeatsSeries.lean | Lines |
| --- | ---: | --- | ---: |
| Calls | 15 | capSeries and sums_capSeries | 8 |
| Rep.calls | 31 | capsLegal (private) and Rep.capCall | 9 + 22 |
| Rep.sequence | 22 | Rep.series | 50 |
| Total | 68 | Total | 89 |

Proof bodies following `:= by` occupy 22 + 10 lines originally and
6 + 12 + 34 here. There is no net line saving. One bespoke trace type,
one induction constructing machine calls, manual tail memory reconstruction
and the cons-case sum of actual costs disappear. The original separate
mathematical telescope in Amortized.lean is bypassed, not counted as deleted.
The one remaining induction converts list membership to `Legal` and carries
no execution or potential. The private adapter accounts for all nine lines
of that conversion. Public glue also remains, including the local launch,
cursor invariant, exact depth to frame inequality, fold conversion, constant
charge normalization and logarithmic arithmetic. The old theorem had no
cumulative union cardinality or source erasure conclusion.

The schedule fixes each returned value through `Call.returned` and the
successive models. `sums_capSeries` checks the original reply equation by
definitional equality. The result exposes typed replies in order through
`Run` and `Eval`, without a separate list index. The generic theorem retains
the peak bound and final invariant. It does not expose a proof of exact
depth or cursor preservation for every member of an arbitrary run. Those
equalities hold in the local construction. The insufficient-stack check
therefore specifies the intended depth. A useful follow-up would retain
a client postcondition on each call and derive `Legal` for model-independent
conditions directly from list membership. Neither change was made here.

## Checks and failures

WSL initially denied sandbox access. An escaped quote then broke the rsync
destination. Using ordinary shell quotes in the authorized WSL command fixed
the path. In the private r33-archive cache, direct Lean checks ran serially
under the shared lock with one environment thread and `lean -j2`. Series,
Series/Amortized and Series/Space passed in order. The first application
check hit maximum recursion depth applying an addition inequality to the
packaged projection. The failed elaboration also contaminated both axiom
reports. Proving the concrete cost with `omega` before packing resolved it
without increasing limits. The final application check passed, including
rejection of insufficient stack at the specified depth and a non-fitting
head request. Both `#print axioms` reports list only `propext`,
`Classical.choice` and `Quot.sound`. No aggregate build was run.
