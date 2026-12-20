# R50. Rejecting an over-limit request

## Design and ownership

The proof author checks a request gate independently of tree descent. The
coordinator owns the common guard tactic and shared builds. This check
focuses on reusing observations and avoiding an unreachable call, within
the round's 25/25/20/15/10/5 priorities.

`Requests.submit` reads `xs[i]` and calls `approve` only for
`amount < limit`. Otherwise it returns zero. The strict rejection case
supplies only `heap.read xs i = .ok n` and `limit < n`. There is no
approval contract in scope at the paired proof. The separate source
equation proves that rejection returns zero at the original heap without
a budget. The resource claims concern successful realizations of this
same program, with work bounded by `20 + 2` and internal depth zero.

## Initial failures and diagnosis

The frontend needed separate typed binders for the index and limit.
After that correction the paired pass left `yesCost` and `yesDepth`
on the call to `approve` and two comparisons against maxima. Both reads
concerned the same heap, view and index. The generated value was fresh.
Neither the author nor the generated context supplied a negative test.

On the isolated goal `decide (n < limit) = false`, normalization left
the decision intact. The original guard stopped at `simp_all made no
progress`. Allowing no progress alone reached arithmetic but `omega`
failed. Simplifying with `decide_eq_false_iff_not` followed by `omega`
closed it. The positive decision equivalence alone misses this case.

## Controls and proof obligations

In isolated WSL scratch, a local derivation
`decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge over.le)` supplied the
Boolean equality for paired and separate passes. This is manual
adaptation from the existing strict inequality. The separate passes
also use statement monotonicity and `ram_bound`. The source equation
uses `submit_eq`, `source_eval`, the read and `Nat.not_lt_of_ge over.le`.
No private proof adapter or change to library code was needed for these
controls. The proof unpacks the conjunction and uses `change` to expose
the ordinary read and order facts.

Before introducing the derived equality, `fail_if_success` checked that
clearing either fact prevented full closure. The initial generalization
checks were inconclusive, as discussed below. Equality of the limit and amount worked
without the derived equality. With neither observation nor order, a
uniform proof required an approval certificate. The structural pass left
a closed comparison containing `callCost`. A first attempt left this
goal open and yielded an invalid axiom report. Adding `decide` proved
the comparison for the same uniform work and depth bounds.

The corrected control file passed `lean -j2 Request.lean` under the
exclusive shared lock with one Lean worker environment thread and the
shared pinned public imports. Scratch `#print axioms` for
`submit_rejected_result`, `submit_rejected`, `submit_rejected_cost`,
`submit_rejected_depth`, `submit_equal` and `submit_bounds` reported
only `propext`, `Classical.choice` and `Quot.sound`.

The caller still justifies the actual read and order. These bounds do
not establish word safety, launch readiness or a physical space bound.

## Public build and integration

Without the derived equality the original separate passes also failed.
`ram_bound` reported that it expected a determined natural inequality.
The updated public build closed the paired and separate bounds, both
standalone Boolean decisions and the equality case. The unknown case
still needed the helper certificate and the final `decide`. Scratch
axiom reports for all six controls above and `approve_bounds` contained
only the same three standard axioms.

The first updated run exposed a mistake in the negative check.
`generalize i = j at read` let the proof succeed. Inspecting the goal
showed that both the observed index and the program entry now used
`j`. The old failure therefore demonstrated only the original guard
problem. Generalizing the target alone kept the observation fixed.
Independent changes of index, heap and view then each blocked closure.
The durable checks cover missing order, missing read, wrong index and
wrong heap. The view check remains in scratch.

After R48 clearance the request program and two proofs were appended
to `Examples/Language/ReadGuards.lean`. The paired proof unpacks the
input once with `rintro`. It needs neither `change` nor a privately
derived comparison, helper bound or intermediate certificate. The
source proof still supplies the mathematical reason for rejection.
The full file passed the locked WSL check. Scratch `#print axioms` for
`ReadGuards.lookup_empty`, `ReadGuards.lookup_empty_bounds`,
`ReadGuards.submit_rejected` and `ReadGuards.submit_rejected_bounds`
reported only `propext`, `Classical.choice` and `Quot.sound`.
