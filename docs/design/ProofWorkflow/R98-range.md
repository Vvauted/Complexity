# R98 Measured range updates

**Full induction passed.** With the committed witness state and bounded
price comparison, all three branches checked in the complete private
copy at the original settings. No extra `apply ArenaReturns.mono` is
needed for charge inference. The four axiom checks for `Visit.measured`,
`Visit.executeAt`, `Visit.execute` and `chmin_total` reported only
`propext`, `Classical.choice` and `Quot.sound`.

## Intermediate driver failures

With `apply ArenaReturns.mono` before
each `arena_measure +calls`, the fixed witness filter selects all helpers
and both children and leaves no open goals. Kernel checking then fails at
`Visit.measured` with `unknown constant 'Complexity.Language.Examples.SegmentBeats.Visit.measured._proof_1_43'`.
This reproduces the split's missing auxiliary declaration below, independent
of the separate budget issue. No public migration on this result.

**Isolated regression.** On the automatic reflexivity build, even
stand-alone skip fails at `arena_measure +calls` with
`maximum recursion depth has been reached` for `toll * 1`. Applying
`ArenaReturns.mono` first, measuring with an unknown charge, then
checking `simp only [Nat.mul_one, toll, layer]` and `omega` succeeds
on precisely that goal with only the standard three axioms. Check
the new `exact Nat.le_refl _` against the large transparent price.

**Raw-type filter update.** Full `Execution.lean` at
unchanged settings reported `maximum recursion depth has been reached`
at each `arena_measure +calls` (38, 41 and 48), including skip with
only `[(routePrice.property, route_eval)] using [fit]`. That same skip
branch previously passed. No options changed.

**Missing declaration.** The isolated split with
`unfold middle at left right ihL ihR` had no open goals but failed with
`(kernel) unknown constant 'Complexity.Language.Examples.SegmentBeats.branching._proof_1_27'`.
Check whether restoring state after a successful witness deletes auxiliary
proof declarations that the returned expression still references.

The isolated split selected `ihL` at `h₂` and requested
`middle lo hi < 2 ^ w`. Supplying the original midpoint proof let the path
reach the join and close the allowance, with two `input` goals left.
Each compared generated environments differing only by
`lo + (hi - lo) / 2` versus `middle lo hi` in a child endpoint. Unfolding
`middle` in the child visits and induction hypotheses handled both.

## Target and prior interface

Keep `Visit.measured` at the original arguments, heap, width, limit and
cursor with depth `d + 1` and work `toll * n`. Induct on the given visit.
Use its observations and equations for the classifier, the two pushes,
the two child visits and the join. The children have distinct inputs,
outputs and charges. No second `Children` witness should be needed.

In private WSL slot 2 the original `arena_measure using [fit]` consumed
the two reads and reached `Beats.routeId` on the original heap with
`a` and `x` added to the locals. The other goal charged both reads and
an unknown continuation against `toll * 1` in the skip case.

A scratch induction using the previous manual interface checked.
It still supplied the classifier's width proofs and total contract,
opened the post and rewrote the returned value and heap, specified each
push witness, proved the midpoint bound, specialized both child proofs
and supplied the join. Destructuring the classifier post with two
`rfl` patterns failed to clear a dependent variable. Rewriting both
equalities worked. The first push also needed `x < 2^w` in this proof.
The induction used `fx.trans_le width` and `indices.trans_le width`.
The terminal, split and full induction checks reported only
`propext`, `Classical.choice` and `Quot.sound`.

For the split, distribute `toll * (nl + nr + 1)` with
`rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]` and use
`refine ArenaReturns.mono ?_ (layer_le _ _)`. Lean infers both child
charges. The remaining path comparison used `simp only [layer]` and
`omega`. Terminal cases exposed `Nat.mul_one`, `toll` and `layer`.
This reuses the compiler-derived layer price without reconstructing
the layer's execution certificate.

## First MeasureCalls build

Checking the candidate in a private copy of the full file failed at
the first call in all three cases. The minimal skip step was

```lean
arena_measure +calls [(routePrice.property, route_eval)] using [fit]
```

Lean reported `no pair for Beats.routeId` and
`routePrice.property and route_eval: No goals to be solved`. The heap
was the projection from the two extended locals over the original
`Beats.chmin_args` and `h`. The same failure occurred after explicitly
supplying all eight classifier inequalities, switching the source to
`route_total lo hi ql qr cap x a h`, and doing both together. A possible
cause is that `Tactic.normalizeValues` can close the callee input during
preparation before `SourceInput.closeWith` runs `unpack` and
`discharge`. This failure precedes any child or allowance comparison.
No public proof change on this build.

The failure also reproduced on the classifier's first premise alone.

```lean
example (two : 2 < 2^w) : 2 < 2^w := by
  run_tac CallInputs.closeWith "measured call premise" Tactic.normalizeValues none
```

The combined command reported `No goals to be solved`. Replacing it
by `run_tac Tactic.normalizeValues` closed the goal. The same contrast
held for reflexive equality of `Beats.route_args lo hi ql qr cap x a`
conjoined with `h = h` as the callee input.

## After the input normalization fix

The skip branch checked with just the route pair. Both other branches
reached the first `Beats.lowerId` call and reported
`lowerPrice.property and Lower.eval: supply the call's undetermined data`
of type `ℕ`. In `cut` the witness was `update : Lower t B p cap h s f`.
In `split` it was `pushL : Lower t B (p+p) x h sl h₁`.

In a cut isolated inside the induction, naming `update` did not fix
selection. Inspecting the actual declaration before the tactic gave
`isImplementationDetail = false`, `decl.type.hasExprMVar = true` and
`(← instantiateMVars decl.type).hasExprMVar = false`. Its head was
`Lower`. The filter in `CallEvidence.witnesses` skipped this declaration
on its raw type. A stand-alone cut with `update` as a parameter had no
such diagnostic. A failed declaration's axiom list is not validation.

The build reducing generated projections and exposing binders behind
the induction motive gave the same two failures. Both diagnostics now
displayed the actual input heap `h` directly. Neither failed call was
a recursive invocation.

## Private refusal checks

The skip controls kept both actual reads and the observed zero action.
Lean rejected each altered entry or pair in slot 2.

* Fixing the width of `routePrice.property` to `w + 1` failed measurement
  matching at `Beats.routeId` on `h`. Using `lowerPrice.property` instead
  found no matching witness. Supplying `route_eval` in both positions
  required a measured returning body.
* Removing only `fhi` exposed exactly `hi < 2 ^ w` as a measured premise.
* With zero available depth, inferring the charge under
  `apply ArenaReturns.mono` left `0 + 1 ≤ 0` in the room goal.
* An allowance covering only the two initial reads left the following
  budget comparison. This tests an actually unpaid path. A decrement
  of the maximum over alternative branches could still pay for skip.

```lean
readCodeSize + (readCodeSize +
  (callCost Beats.program Beats.routeId (routePrice.val + 2) +
    (primCodeSize (Prim.eq (Atom.var Var.here) (Atom.nat 0)) +
      (readCodeSize + (2 * fieldCount Ty.nat + 2) + 3)))) ≤
  readCodeSize + readCodeSize
```

The split controls used the actual constructor hypotheses and two child
measurements still requiring the three endpoint and index bounds. Each
failed at the intended call after all preceding effects.

* Restricting only the source family to `Lower.eval (h := h)` accepted
  the first push and failed at `Beats.lowerId` on `h₁`.
* Pairing `ihL` with `right.eval` and `ihR` with `left.eval` failed at
  `Beats.chminId` on `h₂`. The former source had different arguments or
  heap. The latter measurement failed to match the reached state.
* Removing the join pair kept both recursive calls and stopped at
  `Beats.pullId` on `h₄`, the right child's output.
