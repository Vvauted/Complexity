# R106 · A successful range update on its actual heaps

## Recommended first consumer

Use the successful equation for `Beats.chmin` to prove
`Heap.PreservesOutside (subtreeCells t p) e f`. A member is an
absolute pair `(b.object, b.offset + i)` with `Below p i`,
`i < b.length` and `b` one of the four columns. This is a footprint
of possible writes, independent of the execution. Keeping the local
bound excludes the fictitious part of an unbounded subtree that could
otherwise overlap an adjacent slice of the same object.

The motive varies the actual four handles, node, interval, query,
input heap, result and output heap. It needs no `Visit`, `Rep`, key
bound, separation, width, or recursive size premise. It covers all
read outcomes outside the footprint and preserves heap shape. For the
existing row statement `OutsideTree t e f p`, project the four successful
reads of the old row. The weakest location condition needed by this
projection is exclusion of their four absolute cells. `Separate t`
suffices by `Buffer.Disjoint.location_ne` between columns, and cancellation
of the offset suffices within a column. Equal handles across time alone
do not imply this fact.

The main consumer is [Rep.visit](../../../Examples/Language/SegmentBeats/Bridge.lean).
Its split uses `fl` to transport the right subtree through the left call
and `fr` to transport the left result through the right call. It also
reconstructs preservation of the old parent row for `Rep.join` and
threads `keep` through the join for its caller. Obtain the frame directly
from each child's success and from the completed invocation. This removes
the recursive outside-row conjunct from the internal construction and
the final `keep` bookkeeping. Preserve the public conjunct by projection.
The sibling and old-parent applications still need real non-overlap.
Returning only `f.read t.sm p = .ok s` would miss both child hypotheses
because the last helper already writes the root sum.

## Observations and mathematical premises

In private WSL, `source_trace success calls [route, first, second, left,
right, pull]` on the original declaration exposed both root reads,
two false decisions and six equations on the split. The route's heap
is an output variable until aligned with `route_eval`. The order is
`e → e → h₁ → h₂ → h₃ → h₄ → f`, including the two pushes before
either child, then the left and right updates and the join. Keep the
two induction hypotheses on `h₂ → h₃` and `h₃ → h₄`. Give the
nonrecursive `lower` and `pull` equations their own frame proofs using
the actual writes. Use `Heap.PreservesOutside.write`, `.mono` along
`Below.trans`, and `.trans` along those heaps. The left-child ancestry
at `p = 0` is reflexive. At positive nodes both children are strict
descendants. No proof of termination is used for this direction.

[Rep.visit](../../../Examples/Language/SegmentBeats/Bridge.lean) builds
success from the initial representation by induction on height.
[Visit.eval](../../../Examples/Language/SegmentBeats/Machine/Source.lean)
replays the three cases to get the exact equation.
[Visit.measured](../../../Examples/Language/SegmentBeats/Execution.lean)
uses the two child measurements and the same helper facts.
[Rep.calls](../../../Examples/Language/SegmentBeats/Sequence.lean) needs
the next representation, actual sum and heap, depth and charge from
that same execution. Generated induction consumes success. It cannot
by itself replace the construction of success on all legal inputs.

## A second motive for a conditional resource proof

Use a height allowance `k` with `t.mx.length ≤ p * 2^k`. A successful
`mx.get p` gives `p < t.mx.length` by `Heap.read_eq_ok_iff`. Thus
`k = 0` is impossible. At `k + 1` the same length is at most
`(p+p) * 2^k`, hence at most `(p+p+1) * 2^k`. A motive quantified
over this allowance can specialize both child hypotheses to `k`
on their own entry heaps. At root one of a prepared tree,
`t.mx.length = 2 * 2^h` gives `k = h+1`. This is a sufficient
envelope from an existing input dimension, with no promise about
successful subcalls. The same argument can use the second column.
It uses no assumptions about the data stored or whether a particular
interval will be pruned.

The proposed function bound on the exact input is
`visitBound t p lo hi ql qr cap e (toll * (2^k - 1) + 2) k`.
Two children share the next depth and contribute separate charges.
Use the uniform conditional `routeBudget.property`, `lowerBudget.property`
and `pullBudget.property` with the generated success equations and
the two child bounds. The work recurrence is one local toll plus two
child body allowances. The outer function still pays the two
instructions for initialization. Check the actual compiled prices
against `toll` before claiming the bound.

This is a worst-case tree bound conditional on realization.
It does not pay for an amortized series by the visit-sensitive charge.
The latter needs the relation to `(update x l h u).2`, including
`route_eq`, the old maximum and strict runner-up, and the real merged sum.
Success alone does not imply readiness at a chosen width. For example,
`lower` multiplies a difference by a count using natural arithmetic.
Its successful equation does not contain the strict product bound in
`Lower.mk`. See `no_lower_on_overflow` in
[Machine/Checks](../../../Examples/Language/SegmentBeats/Machine/Checks.lean).

## Private feasibility check before a generated eliminator

I proved the physical frame on the actual declaration, using
`source_trace` and ordinary induction on the above `k` as a temporary
source of child hypotheses. This version requires the length inequality.
The footprint itself needs no such inequality. I separately proved the
projection to `OutsideTree` given only the frame and `Separate`. The
temporary proof opens neither `Visit` nor `Rep`, and takes no future
heap, helper agreement, child result or store witness from its caller.
`#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for both the frame and the projection.

The helper work was real. A blind attempt to compose four stores with
holes in `PreservesOutside.trans` failed to infer the intermediate
heaps. Trying to fill independent metavariables first even left a sum
store using the last count. Naming the final three write equations
from `pull` and matching the earlier sum write at `ls + rs` connected
each heap to the next. `lower` has two writes. The router needs only
the heap projection of `route_eval`. No private recurrence or induction
axiom was introduced.

At the first resource attempt Lean reported
`maximum recursion depth has been reached` at
`source_trace success calls [route, first, second, left, right, pull]`
in the successor case. The target was
`visitBound t p lo hi ql qr cap e (toll * (2^k.succ - 1) + 2) k.succ`
with the two arithmetic inequalities already in context. The resource
attempt is separate from the two passing semantic proofs.
