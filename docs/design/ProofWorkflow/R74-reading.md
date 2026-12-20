# R74 reading notes

## Smallest useful operation

Given a determined `Heap.read` expression, return an optional payload
and proof of that exact successful read. Reuse `SourceGuard.sameRead`
on the unexpanded heap, kind, view and index. Prefer a matching named
equation, then an explicitly selected indexed rule, then current
`Buffer.Contents.read`. Preserve the rule's result expression.

Fix the index from the access before solving premises. Try assumption
up to definitional equality, then optionally `omega` on determined
index bounds. Reject open data, including result-only parameters,
and any remaining premise. Roll back failed candidates. Do not search
arbitrary local implications. Keep the default stopping behavior
when the caller has not requested indexed lookup.

## Two clients

* In `SuffixAutomaton/Machine/Round.lean`, keep the explicit
  `loaded` naming `q` through `found`. Select `seen.read` once for the
  subsequent row reads through `4*q+3`. Its bound is `k < 4*(f+2)`
  and its result is `a.getD k 0`. Converting each result to array
  indexing would recreate the author's work. After stores use the
  successor observation.
* In `Trim.lean`, `scan.advance` has `obs`, `front` and `back`.
  Request `lo` first and `hi - 1` only on the continuing path. Keep
  the bounds used by the endpoint lemmas. The measured proof already
  uses `arena_read` twice. `ReadRange` recovers index and element from
  an existing successful read, the reverse direction.

## Boundaries and proposed controls

`heap_frame` proves read equalities across effects. `framedRead?` tries
known store values and earlier reads with checked transport. Keep that
fallback under `+frame`. Feed a current equation to existing guards or
`+reads`. Leave descriptor and payload checks to the measured rules.
`PeakCompiled` and `MeasuredGuards` already pass individual reads.

Probe Boolean flags in `FramedCalls.lean` after the first clear.
Read `false` at index zero from the returned snapshot and `true` from
the disjoint view only after framing its contents. Reject stale input,
missing separation, wrong view and index one. In `MeasuredStores.shifted`
retain the offset and object checks and the actual Boolean range.
Also try a rule with an unproved extra premise or an unbound result
parameter despite a matching range. Check complete closure and then
restore the missing evidence. These are proposed probes only.
