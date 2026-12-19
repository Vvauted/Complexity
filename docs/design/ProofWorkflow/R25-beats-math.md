# R25 Segment Tree Beats mathematical contract

Namespace `Complexity.Examples.SegmentBeats`. Import `Examples.Language.SegmentBeats.Amortized`. A perfect tree of height h at offset l represents [l,l+2^h) of x : Nat → Nat. Root l=0. Values and caps positive, second maximum sentinel 0. Update `u : Cut` has fields lo hi cap : Nat, half-open, `u.apply x i` takes min inside. `stats x l h : Stats` has fields total top second count : Nat. `update x l h u : Stats × Nat` returns the new root summary and actual visited nodes, including rejected calls. Stop on disjoint or top ≤ cap. Full coverage with second < cap reduces only top and total using count, no recursion. Otherwise visit both children and merge. Children are observed at their logical values (after any pending caps). `query x l h lo hi : Nat × Nat` returns sum and visits.

Prove returned summaries agree with pointwise semantics, full hard nodes lose a distinct value, boundary nodes gain at most one, and telescope over mixed operations. The potential is the sum of local distinct counts, including descendants under lazy tags. This is a logical model, with no claim of machine realization. The source author owns storage, push and pull representation. The bridge must identify logical child states and actual branches.

Priority reference 25% heap, 25% reused facts, 20% calls, 15% control flow, 10% asymptotics, 5% diagnostics. This split task concentrates on the mathematical prerequisites of resource reuse.

## Algorithmic proof and cost units

* `Math/Base.lean` defines finite intervals, suprema, strict runner-up and multiplicity. `merge_stats` partitions a disjoint union. `partSecond` and `partCount` are private local adapters (16 physical lines combined) reconciling each child's statistics with the parent's maximum.
* `Math/Operations.lean` counts one visit per invocation, including misses. Both recursive branches use 1 + left + right. The fast path reads logical fields and computes the exact decrement (top − cap) × count. `lower_correct` proves the decrement identity as an addition before cancelling the subtraction, and separately transports the top class and the lower values. `update_correct` and `query_correct` prove the result projections for arbitrary offsets. Their input x is a logical function. Finite sums, extrema, and pointwise cuts specify fields and logical states. Charging a constant number of machine instructions for evaluating those functions directly would be unjustified.
* `Math/Potential.lean` counts one distinct value per class per logical node. `potential_le` charges at most n per level. `full_drop` finds an attained second maximum using cap > 0. Erasing the top before taking the image under min leaves every image value attainable, so the cardinality strictly decreases. `gain_le_one` bounds a partial image by inserting only the cap. `edges_split` assigns each strict interior endpoint to at most one child. Split points disappear. `partial_edge` supplies at least one such endpoint on partial descent, even for empty ranges.
* `update_bound` pays for both child roots with twice the distinct loss on a full hard branch. Per partial node the same two visits and at most twice one new class cost four. At a stopped node the child induction inequalities still bound logical changes, with each unused root visit cancelled using `visits_pos`. This is why a lazy action needs no physical traversal of its descendants. `query_bound` uses the same edge budget without changing potential.
* `Amortized.lean` uses the actual state trajectory of mixed actions. `telescope` keeps the residual potential. The envelope is q(1+8h) + 2·2^h(h+1), and `visits_log` gives 8(n+q)(1+log₂ n) at n = 2^h. The initial potential is charged. Formation of physical arrays, actual heap effects, compiled steps, auxiliary words and depth require independent proofs. The machine client must relate each field at entry, pushed children, routing, and post-state to this trajectory. A bound for a single compiled update alone cannot pay for a whole online sequence or a compiled range query.

## Recurring author work

`le_top` gives the local inequality. `lower_correct.atCell` and its local `small` both turn non-equality into strict inequality, then apply `le_second`. `full_drop` needs a witness instead and reopens the same supremum. These are mathematical arguments. `covered` and `outside` are shared by query, update and image reasoning. `split_cells` and `apart` are replayed in both merge and sum. The two projections of the counted operation share a definition but proof by induction still repeats branch discrimination in `update_correct` and `update_bound`, and similarly for query. A general traversal interface could retain the branch evidence and both induction hypotheses when eliminating a counted result. It cannot infer the collision argument or the potential.

Early checks exposed an unqualified `sup_le_iff` selecting the binary lattice law, a missing `smul_eq_mul` under these imports, and `omega` treating the edge count at h.succ separately from that at h+1 in `query_bound`. Qualifying the finite-set theorem, rewriting the constant sum directly and typing the boundary inequality at the target height resolve these transports. A shared representation of the interval and normalized endpoint indices would avoid some duplication independently of tactic syntax.

## Measurement

Nonblank theorem lines count statements and proofs together, excluding comments, attributes, imports and definitions. The total file column includes blank lines. These are authored mathematical client costs. No public rules or dependency changes were made.

| Module | Total file lines | Theorem lines | Main responsibility |
| --- | ---: | ---: | --- |
| Math/Base | 123 | 61 | Intervals, extrema and merging |
| Math/Operations | 172 | 123 | Summary update and query semantics |
| Math/Potential | 190 | 153 | Local losses, boundary paths and amortized step |
| Amortized | 87 | 40 | Mixed-action trajectory and logarithmic envelope |
| Math/Checks | 36 | 19 | Zero sentinel and equality boundaries |

In `telescope`, an unqualified successor product rewrite selected another multiplication and left the length product opaque to arithmetic. Instantiating the rewrite with the actual tail length and per-action allowance targets the right expression. This is manual arithmetic normalization, distinct from selecting the potential.

Names were compared with the sibling program and representation declarations in the standalone example. The machine lives in `Complexity.Language.Examples.SegmentBeats` and the logical and representation clients share `Complexity.Examples.SegmentBeats`. There are no changes to sibling files. The proof applies to arbitrary natural-valued functions (including the intended positive inputs), offsets and half-open requests. Only chmin requires a positive cap. No restriction on the number of operations, ordering of requests or distribution of values is used.

## Verification

Direct WSL Lean checks in the assigned private cache with one `lean -j2` at a time under the shared lock accepted all five modules. `Math/Checks.lean` retains two general boundary proofs (19 nonblank statement and proof lines). At an arbitrary positive singleton a zero cap makes the fallback incorrect. At full coverage and cap equal to the strict second maximum below the top, an internal node must visit at least three nodes.

The actual `#print axioms` probes for `merge_stats`, `lower_correct`, `update_correct`, `query_correct`, `full_drop`, `potential_le`, `update_bound`, `telescope` and `visits_log` each reported exactly `[propext, Classical.choice, Quot.sound]`. The diagnostic commands were removed after recording those results. Aggregate checks and machine integration are separate.
