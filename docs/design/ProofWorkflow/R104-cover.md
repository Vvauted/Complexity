# R104 paired launch on a restricted query table

## Entry and obligations

The existing `MixedTable.Ops.query` calls `capped`, which calls
`smaller`. Its unrelated `successor` cannot preserve ranges for every
input, as witnessed by `not_all_ranges`. A `RangeClosedAt` proof rooted
at the query covers just the relevant slots while the original program,
compiled code and placement stay fixed.

The preloaded `FunctionLaunch` carries positive width, code and stack
capacity, argument fit and represented memory. The source contract still
requires contents on the actual entry heap, with an index bound only
for the enabled branch. The disabled resource theorem requires a false
flag, uses body price `4 + 2 + 2` and needs zero internal frames.
The uniform `queryBudget.property` needs two levels. No resource claim
supplies source termination.

The original guide constructed the conjunction for `query_total` by
hand, supplied the resource flag or `True` and gave an explicit depth
comparison for the conditional proof. Its last step projected the
physical address count from the same execution's `Within` evidence.

## Initial default-cover diagnostic

The first public driver reached the cover check from the following
proof with just the original `seen` and `launch` hypotheses.

```lean
ram_execute launch using disabled, (query_total a) as out post paid within
```

`expected RangeClosedAt w program fn` occurred here, on the enabled
uniform launch and on the exact-success launch. The explicit
`via cover` case passed. `ram_source_ranges_at` checks the head of
its target directly. The cover slot of `FunctionWorkDepth.execute_covered_within`
has an `autoParam` wrapper. The same check needs a goal exposing
`RangeClosedAt` at its head.

## Explicit-cover result

With a local `RangeClosedAt w Ops.program Ops.queryId` proof passed
using `via cover`, the disabled path with arbitrary launch depth passed
unchanged, including `within.heapAccesses_card_le`. The one-level and
enabled two-level examples also passed. No prebuilt input record,
`observing` clause or separate capacity proof was needed. The enabled
case used the bare `queryBudget` in scratch. The pointwise check used
`queryBudget.property` with an exact successful evaluation and recovered
both its return value and its final heap.

## Independent refusals

I ran the negative calls with four named results and a trivial
continuation so a mismatch in the final theorem could not explain the
refusal.

* At depth one the uniform budget failed at `queryBudget.nesting.val ≤ 1`.
  The one-level helper failed the function check with `Ops.cappedId`
  where the launch required `Ops.queryId`.
* The disabled price at an enabled entry failed the work and depth
  precondition. Without `hi` the source input remained
  `true = true → i < a.size`. Without `seen` it remained
  `xs.Contents initial a`.
* A fragment rooted at the helper did not cover the query. Supplying
  that fragment explicitly did not silently trigger default inference.
* An otherwise matching evaluation on another heap required
  `initial = stale`. A finite error gave `expected a total specification
  or a successful evaluation with its heap`.

## Default cover after the fix

The refreshed range check strips `autoParam`. The default path now
passes for the disabled query, the enabled query and a successful
equation on the actual entry. The public guide keeps both styles.
The arbitrary-depth example uses the default and names all four
results. The depth-one example supplies `via cover`. The enabled
example closes directly with `queryBudget.property`. The guard checks
also cover the bare uniform budget and the missing enabled index.

The driver now handles the flag, conjunction, cover and capacity
comparison. The author still supplies the launch, the current contents
and the enabled index proof. The guide uses the retained `Within`
certificate to derive the original distinct-address bound, including
the outer frame at the launch allowance.

The final guide and appended pointwise check exited successfully in
private WSL under the exclusive slot 1 lock with
`LEAN_NUM_THREADS=1 lake env lean -j2`. I verified the saved guide
against the tested draft. `#print axioms` on `disabled`, `disabledRun`
and the pointwise execution reported only `propext`, `Classical.choice`
and `Quot.sound`. No timeout or heartbeat failure occurred.
