# R49. Consecutive calls on two borrowed views

## Contract and design

`Implementation.boundedMapPair` calls the same traversal on `xs` and then
`ys`, passing the same limit. The handles can refer to disjoint slices of
one object. The second traversal needs the right array at the first
traversal's **returned heap**. The entry observation alone cannot prove it.

Use the selected resource contract with `boundedMap_total_frame leftContents`
first. Its postcondition supplies the mapped left contents and
`xs.PreservesOutside heap finish`. Together with `xs.Disjoint ys` and
`ys.Contents heap rightContents` this gives the observation at `finish`.
The second resource step only needs `boundedMap_total rightContents`.
The separate source theorem `boundedMapPair_total` still uses both frames
to retain the left result and outside observations at the final heap.
Execution and runner proofs still consume that theorem.

## Caller changes and remaining work

Both proofs now give the two contract pairs to `ram_source_calls` with
the entry conjunction intact. The author no longer names each input fact,
rebuilds feasibility tuples, selects the continuation among open goals or
invokes frame search after the second call. A scratch check with the
individual `ram_source_call` steps and `buffer_frame` already handled
packed facts. The new driver automates that scheduling.

- `boundedMapPair_realizable` supplies width positivity and the two
  pointwise increment bounds to `boundedMap_realizable`. For each view
  the argument check needs its length and the limit below `2 ^ w`.
  Feasibility also needs its contents at the current heap. The totality
  input needs the same contents. Both calls require `1 + 1 ≤ 2`.
- The existing private `boundedMapPairCost` still obtains both
  `boundedMap_costBound` certificates and rewrites their sizes with
  `leftSizeEq` and `rightSizeEq`. Removing these rewrites failed at
  `StmtCostBound.call_seq_uniform`. The inferred witness must depend on
  the two sizes before the arrays are introduced. The first call is
  already exposed after `ram_source_cost_intro` and the two introductions.
  Omitting `ram_source_cost_step` succeeded. Cost and totality inputs both
  require the corresponding contents. No new adapter or explicit charge
  was introduced.

## Scratch controls

Both chains were replayed inside their original proofs, rolling back each
control before proving the unchanged claim. Only the negative paths unpacked
the input to clear one fact at a time. A double `fail_if_success` required
the whole probe to run successfully, including failure of `all_goals done`
and checks of the residual targets. This distinguishes an open precondition
from failure to apply a structural rule.

Removing either separation or the right entry observation left the following
realization premises, with `finish` bound by the first returned postcondition.

```lean
ys.Contents finish rightContents ∧ ys.length < 2 ^ w ∧ limit < 2 ^ w
ys.Contents finish rightContents
```

The cost and source inputs each retained `ys.Contents finish rightContents`.
Strict `ram_call_input` failed on the open goals. Checking against the entry
heap failed. A syntactic guard on the compound target was too strict even
when the printed terms agreed. The controls used `change` with the actual
returned heap and the specified contents.

Supplying `boundedMapPair_total leftContents rightContents` as the second
traversal's specification failed structurally. An extra third pair also
failed. A specification for the correct function instantiated with the
wrong array, `boundedMap_total leftContents`, instead left
`ys.Contents finish leftContents` open. Both paths distinguished a bad
contract shape from an unproved instance.

## Validation and arithmetic

The first shared driver left exactly `body.nesting` and
`body.body.nesting` on the complete realization proof, each
`(1 : Nat) + 1 ≤ 2`. Calling `all_goals ram_call_input` there reported
`No goals to be solved` twice. `all_goals omega` closed both. No arithmetic
fallback was needed on the cost path. In the scratch controls we also
checked failure of `done` after discharging arithmetic so these comparisons
could not mask a missing heap obligation.

The updated public driver (`r49-input-focus`) discharged both nesting
goals with the packed entry premise. Removed `all_goals omega` and
replayed both chains and all controls without arithmetic cleanup. The
missing separation probe now fails `all_goals done` immediately after
the sequence. In a separate deliberately failing run, both the intact
`body.body.hfeasible` conjunction and the single `body.body.hpre` goal
produced the same diagnostic from `ram_call_input`.

```text
could not establish this part of the call input
  ys.Contents finish rightContents
```

Here `finish` was introduced by the first call and its postcondition
still contained `xs.PreservesOutside heap finish`. No arithmetic goal
remained. This caller uses whole-view observations and has no read
equality premise at either call boundary.

The isolated WSL directory was `~/complexity-loop-night/agents/r49-pair`.
Checks used the pinned public `LEAN_PATH`, `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-second.lock" lean -j2 Pair.lean`. The
scratch controls passed. A fresh copy of the migrated caller with only
diagnostic commands added passed through the complete runner.
`#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`
for `boundedMapPairCost`, `boundedMapPairBodyBound`,
`boundedMapPair_realizable`, `boundedMapPair_costBound`,
`boundedMapPair_execute` and `boundedMapPair_runUntil_le`.
No shared build or library edit was performed.
