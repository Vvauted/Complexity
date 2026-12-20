# R45 array review

## Design and ownership

Check whether an author can keep a slice within its reserved extent and
protect another view while actually exchanging arbitrary entries. Use the
same public statement for the direct proof and the one using `Heap.Change`.
Keep both successful writes and their common intermediate heap visible.
Use the original values for both stores, including when the indices coincide.
Check the affected read separately from the external frame.

This review owns the checked manual page and this log only. The coordinator
owns integration and shared builds. The reference split is 25% frames, 25%
fact reuse, 20% calls, 15% control, 10% bounds and 5% diagnostics and docs.
This slice concentrates on frames and reuse across two store proofs. There
is no compiled call or time measurement here.

## Baseline and adaptation

The shared library started at the reported 7146672. Publication of the core
preceded the first saved probe. There is no prepublication timing or binary
comparison. I saved the direct control and its report before testing the new
interface. It imports only `Complexity.Language.Heap.Frame`. The later
`DirectClient` run also includes the identical downstream theorem.

The direct proof uses `Contents.write_exists` twice, simplifies the intermediate
bound, result size and capacity, then composes two `PreservesOutside.write`
proofs directly at the original footprint. Both indices are already bounded
by the initial size. No intermediate frame rewrite is needed in that proof.

| Nonblank lines | Direct | Change |
| --- | ---: | ---: |
| Shared definition of absolute cells, including signature | 2 | 2 |
| Store helper statement | 0 | 3 |
| Store helper proof | 0 | 2 |
| Exchange proof | 6 | 6 |
| Disjoint client proof | 6 | 6 |
| Total including helper statements, excluding identical client statements | 14 | 19 |

Proof counts start after `:= by` and include continuations. Both versions
also have the same nine lines of exchange statement and six lines of
client statement, including the dependent index proof in the result.
There are no private helpers, local tactics or other adapters.
The two-line store proof packages the actual write, final contents, size
lemma and frame membership. Its two uses move the membership arguments
out of the caller. The caller transports the second bound and final capacity
with `.preserve`, feeds `.represented` to the second store and gets size
and frame from `.trans`. This makes the join explicit but costs five extra
lines for this small example. Keep the direct proof when only two raw
writes need framing. No representation adjustment or additional API is
needed for summaries already supplied by routines.

## Validation and failures

WSL inherited the Complexity root. The sandbox initially denied WSL access.
The approved rerun used isolated `~/complexity-loop-night/agents/r45-array`
with the public pinned `lake env printenv LEAN_PATH`, `LEAN_NUM_THREADS=1`
and one `flock "$HOME/.complexity-loop-build.lock" lean -j2 FILE.lean`
at a time. Each scratch file has a matching .log. No shared build ran here.

* `Direct` failed because simplification needed the local definition of
  `tmp` and frame membership needed an explicit allowed set. `Exchange`
  passed after supplying both and naming the capacity witness.
* `HeapChange` initially omitted the explicit bound argument of
  `Array.size_set`. Only the corrected runs count. `Checked` copied the
  manual source and appended scratch-only `#print axioms` checks.
  It and `DirectClient` passed. In both, `cells` has no axioms.
  `exchange` and `exchange_disjoint` in both versions and `store` in
  `Checked` report only `propext`, `Classical.choice` and `Quot.sound`.
* Discarded `Rejected` due to shell expansion of documentation backticks
  and a missing namespace opening. `Negative` also had a truncated closing
  namespace. The clean `Controls` run failed at exactly six intended terms.
  Line 25 cannot use reflexivity between different heaps without an effect.
  Lines 30 and 35 reject the wrong middle heap and wrong middle array
  independently. Line 40 cannot strengthen a non-strict capacity bound to
  a strict one. Line 43 cannot use size equality as array equality. Line 47
  leaves the exclusion of the neighbor's cells as a required argument.

## Remaining obligations

The author supplies initial contents, valid indices, the initial end bound
and disjointness for the neighbor. The capacity predicate concerns a slice
end in object coordinates. It establishes no RAM reservation or word fit.
The client converts disjointness to physical exclusion using the observed
length. It proves the final read at the second index differs when the
original entries differ. A frame for the full slice cannot recover a
particular untouched interior cell by itself. Keep the exact updated array
or a narrower effect for that purpose. No execution, termination or cost
follows from the summary alone.
