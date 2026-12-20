# Local measurements for two bisection calls

**Resolved on the restricted comparison build.** The real `toll`
case now reports `ambiguous measured call to Divide.peakId. Supply one
applicable pair`. Explicitly listing the two original measurements
with `peak_total a` passes the whole proof in the same context.

**Original ambiguity diagnostic.** Both `Run` hypotheses below work alone
as the pair. Adding just
`have loose := ArenaReturns.mono left (work_le toll (n / 2))`
before `arena_measure +calls recursive (peak_total a)` produced
`maximum recursion depth has been reached` at that tactic. The two
left charges are `work toll (n / 2)` and `(2 * (n / 2) + 1) * toll`.
I discarded this as an ambiguity check. Direct `rfl` comparison of the
two charges also reached the recursion limit, as did applying one
`Run` proof at the other type. With a symbolic `k` in place of `toll`,
`rfl` gave an ordinary mismatch and selection rejected ambiguity.
The symbolic explicit proof left a separate arithmetic comparison at
`ram_bound [toll]`. The guide uses the real price throughout.

**Resolved on the updated MeasureCalls build.** The identical local
proof with `Run` passed. The explicit pair list and a separate test
unfolding `Run` at the two measurements also passed. No unfolding
or local adapter is needed. All three checks reported only
`propext`, `Classical.choice` and `Quot.sound`.

## First diagnostic

`arena_measure +calls recursive (peak_total a)` failed with
`no local measured proof for Divide.peakId at this call`. Context
contains `size := obs.size_eq`, `room := depth_half two` and these
two fully specialized local proofs (plus the original premises below).

```lean
have right := measured (limit := limit) (cursor := cursor)
  (lo := lo + n / 2) (n := n - n / 2) width obs (by omega) fits small
have left := measured (limit := limit) (cursor := cursor)
  (lo := lo) (n := n / 2) width obs (by omega) fits small
```

The goal was `Run w limit cursor xs h lo n (work toll n)`. No cost
comparison had been requested.

## Design

Use the actual `Divide.peak` in
[PeakCompiled](../../../Examples/Language/PeakCompiled.lean). The
nonterminal branch at `(lo, n)` reaches `(lo, n / 2)` and then
`(lo + n / 2, n - n / 2)`. Give the measurements in the reverse
order. The second call uses the heap preserved by `peak_total a`.
The shared cursor does not distinguish the two entries. The offsets
still differ even for equal half lengths.

The intended ambiguous pair uses the original `work toll (n / 2)` and
the existing `work_le` envelope `(2 * (n / 2) + 1) * toll`. Both follow
from the same measured execution by `ArenaReturns.mono`. For a positive
toll the wider allowance plus the right child alone exceeds the entire
parent budget. Selecting by price would conceal the ambiguity.
Explicit pairing should let the author choose the original measurements.

The author still supplies the real interval bound and contents, width,
view length and cell ranges. Use `depth_half` for shared stack capacity
and `work_half` with the existing compiler-derived `toll` for work.
Check omission of one child, a stale cursor, an unproved strict bound
and the independent need for the source domain.

## Final guide and controls

[RecursiveCalls](../../ComplexityDocs/Verification/RecursiveCalls.lean)
checks the nonterminal caller on the existing compiled maximum. In
`halves` the author gets both measured children directly from
`Peak.measured`. Local selection finds each in the correct order using
one `peak_total a`. No manual argument packing, callee return agreement,
heap equation or unfolding of `Run` was required. The range hypotheses,
the two subinterval proofs, `depth_half`, and the final comparison by
`work_half` and `ram_bound [toll]` remain. The proof addresses a measured
body. It does not change the launch or the execution theorem.

`coarseExceeds` uses `work_split_eq`, positivity of the left length and
strict multiplication by a positive toll. The specialization checked
`0 < toll` by decision. Thus even before local work is added, the
affine left allowance and the original right allowance together exceed
the target. `chooseHalves` keeps the wider proof in scope. It checks
rejection of local search and then explicitly selects the original
pair for each child without changing the inputs or target.

Seven unguarded variants ran on the final build in addition to the
guide's embedded checks.

* Removing either half left only the measurement for the wrong entry.
  Pinning the left cursor at `cursor + 1` specifically named `stale`
  in the mismatch report.
* Requiring `2 < n` when only `2 ≤ n` is known failed a premise of
  `restricted`. Clearing the contents observation separately left no
  pair for the source input despite the two measured returns.
* Both prices at the identical left entry produced the ambiguity
  diagnostic above. No recursion or heartbeat limit was involved.
* Removing the depth comparison left both `depth (n / 2) + 1 ≤ depth n`
  and `depth (n - n / 2) + 1 ≤ depth n` open.

The published Windows text matches the checked guide without private
queries. All checks used isolated WSL slot 1 under the shared lock,
pinned public dependencies, `LEAN_NUM_THREADS=1` and `lean -j2` with
unchanged limits. `#print axioms` on `halves`, `coarseExceeds` and
`chooseHalves` reported only `propext`, `Classical.choice` and
`Quot.sound`. No example or registration file was edited.
