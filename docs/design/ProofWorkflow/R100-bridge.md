# Two actual allocations from one outer success

## Result on the public driver

The first run of `arena_measure from success using [prependMeasured]`
left only `case budget`. With
`charge := callCost Source.program Source.prependId (prependBodySteps + 2)`,
the target was

```lean
charge + (charge + (2 * fieldCount Source.signatures[Source.prependPairId].result + 2))
  ≤ prependPairBodySteps
```

`case budget => rfl` closed it. The independent arithmetic check below
also shows that this particular allowance cannot be reduced by one
using the same charges. No arithmetic adapter was added to the chapter.

The [checked chapter](../../ComplexityDocs/Verification/TraceMeasurement.lean)
imports `ComplexityDocs.Verification.MeasuredCalls` and uses its public
`prependMeasured` directly. The observed first equation has arguments
`second, tail` and begins at `heap`. The second has arguments
`first, callValue₁` and begins at `callHeap₁`. The final value and heap
are identified with the outer result. Both calls reuse depth 1 under
the same parent depth 2. The author supplied no intermediate arguments,
source contracts for the children, allocation equations or agreement
proofs. No explicit optional-tag hint was necessary.

`pairFromSuccess` needs the exact outer success, positive width, two
head ranges and room for six words. `pairMeasured` obtains that success
from the represented input, retaining the mathematical output relation.
It uses `FunctionTotal.of_eval_at` and `ArenaReturns.observe` to attach
the exact returned root and heap to the measured outcome. Transport
of this outer postcondition is still explicit. The conclusion supplies
the list, final cursor and body bound together. It makes no claim of
a launch or an exact equality for all measured steps.

## Proposed interface

Use [LinkedListAllocation](../../../Examples/Language/LinkedListAllocation.lean)
and the existing `NativeConstruction.Source.prependPair` body. The
caller first prepends `second` to the old tail, then prepends `first`
to the returned root. Both calls use `Source.prependId`. The second
entry has a fresh heap, a new root and the advanced arena cursor.
This tests reuse of one measurement at distinct entries.

```lean
success : Source.program.eval Source.prependPairId
    (Source.prependPair_args first second tail) heap = Part.some (.ok result, finish)

arena_measure from success using [prependMeasured]
```

The target is `ArenaReturns` at depth 2 from `cursor` to `cursor + 6`
with `prependPairBodySteps`. Use the real `prepend_ready_cost` witnesses
packaged as `ArenaReturns` at depth 1, from the reached cursor to
that cursor plus 3, with `prependBodySteps`. The existing adapter in
[MeasuredCalls](../../ComplexityDocs/Verification/MeasuredCalls.lean)
is now public.

Required evidence is positive width, word fit of both heads, and
`cursor + 6 ≤ limit`. `ValueFits.option_node positive tail` supplies
the initial optional tag if needed. No input supplies a child equation,
root, intermediate heap, allocation agreement or list separation.
The caller should be able to get the outer equation from
`prependPair_refines` and the represented input alone.

The existing `arena_measure +calls` takes pairs including a separate
source certificate for each use. The new driver should dispatch one
measurement twice from the exact outer equation. Reject a stale heap
or cursor, missing head fit, insufficient room or depth, an unrelated
success and an underfunded core. Keep initial loading, outer wrapper
and machine launch outside this core measurement.

## Feasibility before the new driver

In a private check I obtained the exact outer equation and list relation
from `FunctionTotal.iff_eval.mp (prependPair_refines (first, second, values) trivial)`
at the observed entry. `FunctionTotal.of_eval_at success` and
`ArenaReturns.observe` retained the actual root and final heap of the
same evaluation. A postcondition implication then recovered the list
`first :: second :: values` there, together with cursor and step bounds.
There was no need for a separate correctness proof of either constructor.

The old measurement route passed in this check but still consumed
two specialized `prepend_refines` contracts, with mathematical inputs
`(second, values)` and `(first, second :: values)`, alongside the
constructor measurement. I used a private packaging of the existing
`prepend_ready_cost` proof only for this preliminary test. It will not
be included in the new chapter. The locked WSL slot 1 check passed
with the pinned imports and unchanged settings. The package and the
combined postcondition theorem reported only `propext`, `Classical.choice`
and `Quot.sound` under `#print axioms`. This validates the surrounding
argument. The final driver checks used only the public helper.

## Controls and verification

The public chapter retains stale heap, stale cursor and missing first
head range checks. Separate unguarded private variants gave these results.

* Fixing either starting heap or cursor at its original value failed at
  the second call with a measurement mismatch. The matching diagnostic
  displayed the source proof as `?m✝` even though the extracted equation
  was available. Showing the reached call number would help distinguish
  the two invocations of the same function.
* Removing `firstFits` or providing only five words left a measured call
  premise unprovable. Depth 1 left `1 + 1 ≤ 1` at both calls.
* Omitting the helper requested a measurement for call 1. An outer
  success on a different heap failed the source entry check. A fault
  equation was rejected as an unsuccessful invocation.
* The core price minus one failed the reflexive comparison. A separate
  proof rewrote the published price by its definition and used `omega`
  to prove the negation of that inequality.

The final chapter passed in isolated WSL slot 1 under the shared
exclusive lock with the pinned imports, `LEAN_NUM_THREADS=1`, `lean -j2`
and unchanged settings. `#print axioms` on both chapter theorems
and the private underpayment check reported only `propext`,
`Classical.choice` and `Quot.sound`. No failure used a timeout.
