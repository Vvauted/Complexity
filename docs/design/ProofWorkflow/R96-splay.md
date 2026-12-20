# From actual splay invocations to a potential sum

## Where the costs come from

1. [ResourceBasics](../../../Examples/Language/Splay/ResourceBasics.lean)
   bounds one layer with emitted body size, the recursive call overhead,
   two rotation allowances and fixed work. Each rotation allowance covers
   either direction. [SplayWorkDepth](../../../Examples/Language/SplayWorkDepth.lean)
   proves `splayLayerBound * (searchDepth key query tree + 1) + 2` and
   `splayDepthBound tree` for the same function. The final two instructions
   initialize the return flag. The depth bound comes from tree descent.
2. [Compiled](../../../Examples/Language/Splay/Compiled.lean) defines
   `splayInvocationBound` by applying `callSteps` to that body allowance
   and adding one for halt. `splayInvocationBound_le` uses
   `callSteps_eq` to absorb the fixed invocation overhead into
   `splayInstructionFactor = splayLayerBound + 2 + callSteps … 0 + 1`.
   The resulting bound is the factor times `searchDepth + 1`, including
   the zero-depth case.
3. [Sequence](../../../Examples/Language/Splay/Sequence.lean) uses
   `splay_execute_within` for each actual access. It constructs a launch
   with the current heap representation, arguments that fit and common
   capacity at half the initial node count. The paired proof's
   `execute_covered_within` consumes `splay_total`, its resource input,
   range coverage and a depth comparison. One outcome gives the actual
   return, step bound and address evidence. The step bound composes with
   `splayInvocationBound_le`. The series charges the preloaded invocation
   including call, return and halt. Host scheduling and loading remain
   outside that boundary.
4. `Complete.run_with_space` carries that outcome through
   `CallSeries.AdvancesWith`. The postcondition records the returned root,
   rotation certificate, frame and cost for the actual result. The next
   launch uses `Source.State.ofRam` of the previous target.
   [CallSeries](../../../Complexity/Computability/Ram/Compiler/Language/CallSeries.lean)
   provides the runner equations and `steps_eq`. The constructed
   `SplayRunHistory` uses `chain.steps` and projects `trace` and
   `instruction_bound` from the same `chain.post`. The former identifies
   rotations with the current search depth. The latter supplies `costs`.
5. Both sum estimates use those projections and rewrite
   `history.initial_tree`. The sequence wrappers and `Complete.run`
   project the estimates. `Complete.splay_tree` uses the prepared
   representation at a sufficient width and rewrites the numbering size.
   None of those clients needs to price the mathematical relation.

## Remaining work outside the sum theorem

The single-call `splay_execute` and series `splay_execute_within` both
invoke the paired execution rule and compose with the same overhead
lemma. The latter also requires the uniform depth comparison and keeps
address evidence. The overhead arithmetic itself is proved once.
The series repeats the initial-tree rewrite and the specification of
the focus and rotation sequence for the two sum results.

[AccessCost](../../../Examples/Language/Splay/Complete/AccessCost.lean)
separately casts and scales `history.instruction_bound` and
`history.trace.access`, then sums the focus-sensitive charges over a
prefix. Those charges vary with the selected subtree. A constant root
rank would lose information there. The current migration leaves this
module unchanged. Nonnegativity when discarding final potential and the
shape-uniform initial potential bound remain explicit in `Amortized`.

## Planned driver check

Rewrite the logarithm using `← rank_eq_log_numNodes`. Supply the actual
`costs`, the unscaled tree potential and charge `3 * rank (trees 0) + 1`.
The extra unit inside the implementation bound must produce the second
unit in the final per-access charge. The remaining proof uses
`SplayTrace.rotations_add_potential_le` and leaf-count invariance from
`rank_eq_initial_of_traces`.

Check the empty range and the unchanged public downstream estimates.
Probe missing cost evidence, mismatched step or rotation indices,
missing startup, omitted initial credit and incorrect final credit.
Inspect the raw failures and check axioms in private WSL slot 1.

Before driver integration, the exact proposed universal local inequality
passed in isolation against the pinned public imports under the slot 1
lock with unchanged settings. After the rank rewrite, `simpa only
[add_assoc, add_comm, add_left_comm] using access` sufficed.
`#print axioms localAccess` reported only `propext`, `Classical.choice`
and `Quot.sound`.

## Driver and integration results

`sum_steps_add_potential_le` now imports the driver through
`Complexity.Analysis.AmortizedTactic`. Its statement and all other
statements are unchanged. The proof rewrites the initial logarithm
to rank and applies

```lean
amortized_bound using costs potential (fun i => potential (trees i)) charge (3 * rank (trees 0) + 1)
```

The only remaining obligation is the universal access inequality above.
The proof still identifies the current rank with the initial rank and
reorders the summands. The driver handles casting the natural steps,
scaling by the nonnegative factor, summing, counting the fixed charge
and factoring the endpoint. No private price conversion was needed.

Six unguarded variants checked the boundary in scratch.

* Passing the tree certificates instead of costs required a natural
  step bound.
* Summing `steps (i + 1)` failed to match the transfer's left operand.
  Changing just the units in the cost premise to `rotations (i + 1)`
  reached the local inequality, where the real access lemma for
  `rotations i` failed to match.
* Replacing the final per-access `+ 2` by `+ 1` or deleting the initial
  potential failed at the total allowance. Both reported that the
  total must include the initial potential and all fixed charges.
* Dropping the final potential directly failed at the left operand.
  The existing `sum_steps_le` separately proves nonnegativity before
  discarding it.

The published file matched the checked text. In isolated WSL slot 1,
I compiled a fresh copy as a private module, then checked a copy of
`Sequence.lean` with only its amortization import redirected to that
module and private checks appended. Both checks used the shared lock,
the pinned public dependencies, `LEAN_NUM_THREADS=1` and `lean -j2`.
The empty range instantiated directly at zero with no positivity
premises. The first scratch version used an unnecessary `simpa`.
Direct application passed without warnings. All three sum theorems,
`Complete.run_with_space`, `splay_sequence_runUntil` and
`splay_sequence_runUntil_log` reported only `propext`,
`Classical.choice` and `Quot.sound` under `#print axioms`.
