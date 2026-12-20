# R98 — measuring recursive bisection

## Latest driver check

No remaining Peak blocker. The complete public file passed again with
`(ih, peak_total a)` and no explicit `ArenaReturns.mono` in `measured`.
Private checks accepted the inline two-child price, a transparent named
price obtained by inference before introducing the inputs, and child
proofs with inline `by omega` interval arguments. Both price forms closed
directly. The public recurrence still needs its explicit comparison.
The checks below reproduced their expected outcomes. A further test at
`recursivePrice x y - 1` left `case budget`. The private price and
inline-proof checks and the public module's axiom checks used only
`propext`, `Classical.choice` and `Quot.sound`. No further Lean edit.

## Two measured children

The standalone branch in `Examples.Language.PeakCompiled` accepted
`arena_measure +calls [(first, peak_total a), (second, peak_total a)]`.
Given the actual child `Run` measurements, `obs.size_eq` and
`depth_half two`, this closed the original two-call branch with
`C x + (C y + 11) + 28`, where
`C z = callCost Divide.program Divide.peakId (z + 2)`.
Each child pays its own initialization. The first result restores the
heap for the second. The unknown comparison of the actual results pays
the maximum of its two return paths.

## Initial driver and direct induction

The first attempt at `arena_measure +calls [(ih, peak_total a)]` reported
`no pair for Divide.peakId on heap`, then
`ih and peak_total a: expected a measured returning body`.
The displayed induction hypothesis was
`∀ m < n, ∀ {lo : ℕ}, lo + m ≤ a.size → Run w limit cursor xs h lo m (work toll m)`.
Supplying just the child sizes gave the same message. Ordinary
`dsimp only at ih` made no progress.

Restating the displayed binder structure with `change` reached the second
call but gave `the selected proof cannot be applied at this call`.
The selected price contained
`work toll ((Atom.var Var.here.there).eval (State.cons callResult✝ …).locals)`.
The second size is independent of the first result. The generated
projection still contained the local result before the budget was fixed.

The complete private copy of `PeakCompiled.lean` passed with the
original theorem head, budget `work toll n` and depth `depth n` by
specializing only the strict size decreases.

```lean
have room := depth_half two
arena_measure +calls [(ih _ (half_lt two), peak_total a),
  (ih _ (sub_half_lt two), peak_total a)]
case budget =>
  refine le_trans ?_ (work_half toll two)
  ram_bound [toll, layer]
```

The driver inferred both starting offsets and proved the interval
premises. The author supplied `obs.size_eq`, the split at `2 ≤ n`,
the depth bound and the work recurrence. The base cases split zero
from one, rewrote `work_zero` or `work_one`, and used `arena_measure`
with `obs.read hi` for the singleton. No symbolic child budget package
or private adapter was used in the replaced proof. The existing `layer`
still defines the original toll. The rest of the file was unchanged
apart from importing `MeasureCalls`.

## Resolution and public adoption

The first input-normalization fix left the bare hypothesis and
second-call projection failures above. The next published driver
opened the remaining binders under the induction motive and reduced
generated argument projections before matching. Both issues are
resolved. The complete file now passes with this recursive case.

```lean
have room := depth_half two
arena_measure +calls [(ih, peak_total a)]
case budget =>
  refine le_trans ?_ (work_half toll two)
  ram_bound [toll, layer]
```

The same hypothesis serves both calls. No explicit child lengths,
offsets, proofs of strict decrease, call-by-call resumption or local
statement of the motive remains. The driver checks the two smaller
lengths and the source preconditions on the reached arguments.
The author still supplies the array observation and its size, the
case split, `depth_half`, `work_half`, the singleton read and the
algebra relating the inferred path to the existing toll. The original
definition of `layer` retains its independent symbolic calculation.
Only the import and `measured` proof changed in
`Examples/Language/PeakCompiled.lean`. Its theorem head, `Run`,
`layer`, `toll`, `price` and launch statements are unchanged.

## Checks on the final driver

* Reversing the two supplied pairs succeeded at the same price. Giving
  the first measurement twice failed at the second entry. A stale heap
  for the second child or width `w + 1` for the first gave the same
  general mismatch message about heap, width, limit, cursor or body.
* Using a source theorem in place of a measurement reported
  `expected a measured returning body`. An unrelated scan contract
  reported `contract for another program or callee`. Selecting
  `peak_total bad` for the second child left the specific missing fact
  `xs.Contents h bad` even with a valid measurement.
* With parent depth zero the two premises remained
  `depth (n / 2) + 1 ≤ 0` and `depth (n - n / 2) + 1 ≤ 0`.
  Reducing the fixed 28 to 27 left `case budget` with both calls
  present. These negative checks ran separately from the accepted file.

The migrated Windows module was copied into the private WSL directory
and passed without warnings under the slot 1 lock with the pinned
imports, `LEAN_NUM_THREADS=1`, `lean -j2` and unchanged settings.
Scratch `#print axioms` on `measured`, `execute` and `peak_total` listed
only `propext`, `Classical.choice` and `Quot.sound`. No shared build.
