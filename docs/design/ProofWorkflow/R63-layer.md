# R63. Select the state witness before solving ranges

## Scope and finding

The current `SegmentBeats.Machine.Layer` was checked in private scratch
with its existing reads, branch contracts, two symbolic child prices and
all seven calls. The source totals and continuation proofs stayed in place.
This probe covers witness reuse, heap identity and call pricing in the
25/25/20/15/10/5 reference mix. No public Lean change or helper was made.

**Ordinary application works once the mathematical data are fixed.**
The remaining issue is choosing the same witness for both the measured
and source theorems without searching for an arbitrary invariant.

## What Lean inferred

* The route accepted `(by apply routePrice.property <;> assumption)`
  with the existing `route_total lo hi ql qr cap x a h` and `+guards`.
  The call fixes `w limit cursor lo hi ql qr cap x a h`. The eight
  explicit word premises use `two flo fhi fql fqr fc xf af`. No update
  witness is needed. The existing `xf` and `af` follow from the payload
  bounds and width.
* For `lowerPrice.property`, the entry constrains the three projected
  views, position, cap and current heap. The width, limit and cursor are
  shared with the caller. The body fixes depth zero and its compiler
  price. The mathematical bound `B`, returned sum `s` and final heap
  `f` are absent from the measured conclusion. The projected views
  alone do not specify the entire `Views` record. The selected
  `Lower t B p cap h s f` fixes those data. The remaining proof premises
  are `Fits t w`, the width inequality and two word bounds.
* For `pullPrice.property`, the entry constrains the four columns,
  parent, both child positions, both actual sums and heap. The selected
  `Pull` fixes the corresponding record, `B` and finish. What remains
  is the record fit, width inequality and parent word bound.

## Checked alternatives

Unrestricted `apply lowerPrice.property <;> assumption` and its pull
counterpart failed. The goal `?B ≤ 2^w` admitted an unrelated strict
bound by definitional equality. The cut chose the successor of the
route result. The two pushes chose the successors of the midpoint and
`sl`, respectively. The pull chose `rs.succ`. The resulting `Lower` or
`Pull` goals could not match the actual witnesses.

This ordinary proof worked in the full layer, substituting the selected
proof and theorem at each helper invocation.

```lean
arena_call using (by
  apply lowerPrice.property
  all_goals try exact pushL
  all_goals assumption), (lower_total pushL)
```

It still spells the witness twice. The `try` is a probe and does not
enforce selection if the intended witness mismatches. A second version
also passed at the cut, both pushes and the pull.

```lean
arena_call using (by apply lowerPrice.property (B := B) <;> assumption), (lower_total pushL)
arena_call using (by apply lowerPrice.property (B := B) <;> assumption), (lower_total pushR)
```

The latter names each witness once but asks context search to choose
the measured proof. Here `pushL` concerns position `p+p` at `h` and
produces `h₁`. Only then does `pushR` apply at `p+p+1` on `h₁` and
produce `h₂`. The recursive calls take `h₂` to `h₃` and then `h₄`.
The pull uses `h₄` and both returned sums. The measured conclusion
alone cannot select a source postcondition. A shared command should
require the supplied witness to specialize both theorems, check the
actual callee and entry, and only then solve determined proof premises.
No additional range solver was needed for this caller.

## Validation and failure controls

All runs used private WSL scratch `agents/r63-layer`, the pinned public
Lean path, the exclusive slot 2 lock, `LEAN_NUM_THREADS=1` and `lean -j2`.
The existing heartbeat setting and assumptions were unchanged. The
bound-anchored proof and the final controls both checked the price
against the public `layer` by `rfl` for arbitrary `lhs rhs`.
`#print axioms` on `checkedLayer` and `pricePreserved` reported only
`[propext, Classical.choice, Quot.sound]`.

An outer `fail_if_success` around an invocation with a nested `by`
reported success before the nested proof failed on `2 < 2^w`. The
failed declaration also produced recursion-depth diagnostics. Moving
checks into the term before applying the theorem still left two
unreachable tactics after attempted context clearing. Those attempts
were discarded. The final harness guarded individual proof obligations
after application, fixing `B s f t` explicitly in the cut control.
Removing `two`, `width` or `update` prevented the corresponding premise
from closing. Supplying `pushR` for the first push, fixing the second
push heap to `h`, and removing `roomL` before the recursive pair each
failed as intended. Restoring the original evidence completed the
actual layer without warnings. No controls use a later postcondition
to justify an earlier call.

## Migration with the published R63 API

The four real helper calls now select `update`, `pushL`, `pushR` and
`join` once each. For example, the consecutive pushes use

```lean
arena_call using lowerPrice.property, lower_total given pushL
arena_call using lowerPrice.property, lower_total given pushR
```

The chosen witness specializes both rules before solving the remaining
proof arguments. No explicit `B`, ordered list of fits or separate
`p+p < 2^w` lemma was needed. The right child bound still serves the
earlier branch arithmetic. The route, both recursive visits, midpoint
normalization, heap chain and actual postconditions remain unchanged.
There is no client adapter.

The scratch comparison against the public R61 layer proved the same
price by `rfl` for arbitrary `lhs rhs`. The separate guarded run rejected
the right witness at the left push while the correct one remained in
scope. It also rejected the old heap at the second push, an unrelated
source contract for the pull, a scalar fit offered in place of the cut
witness and missing left-child room. Supplying `lower_total pushR` with
the correct left measurement prevented proceeding through the next call.
Some deliberately failing commands left unreachable trailing tactics
in that scratch harness. Both successful comparisons reported only
`[propext, Classical.choice, Quot.sound]` for the candidate and equality.

For the missing-fit probe the scratch entry exposed just the four fields
of `fit` so that clearing the record did not leave a second copy of it.
Lean rejected the cut with `could not establish this part of the source
call precondition` on `Fits t w`. An outer `fail_if_success` also reported
unexpected success before the generated proof finished. Removing
`width` directly in a separate run gave the same precondition diagnostic
on `B ≤ 2 ^ w`. Neither rejected file counts as a checked proof.
Error recovery reported `sorryAx` there. For generated proof arguments,
check the declaration's elaboration errors rather than relying on an
outer tactic guard alone.

After applying the migration to Windows, the freshly synchronized source
matched the tested candidate byte for byte. The full module passed again
with the original settings under the same slot 2 lock. A scratch-only
`#print axioms` on `layer` reported only
`[propext, Classical.choice, Quot.sound]`. No shared build was run.

## Resolved in the strict public build

The earlier delayed failure in the generated `given` application is
resolved on `r63-strict`. Scratch `fail_if_success` now catches the
invocation itself when `fit`, `width` or the payload fit `fc` is removed.
No trailing `done` or check inside a nested proof was needed. The
missing-record control exposed the individual fields as before. The
payload and width controls also passed with the ordinary `[fit]` entry.
Restoring the evidence completed the same cut. The wrong witness,
unrelated specification, stale heap and missing recursive room controls
passed again. The tests stayed in isolated slot 2 scratch.

The synchronized Windows module matched the migrated source and
compiled on the strict build. With the saved R61 definition in the same
scratch check, `strictPrice` proved equality by `rfl` for arbitrary
`lhs rhs`. The layer, saved definition, strict equality and both guarded
comparisons reported only `[propext, Classical.choice, Quot.sound]`.
All final strict checks passed without warnings or recovery axioms.
