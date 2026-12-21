# R106 Successful bisection on a borrowed interval

## Client and boundary

Use the existing `Divide.peak xs lo n h` from `Examples/Language/Peak.lean`.
This is a two-child computation even when the two maxima are equal.
Only the singleton reads a cell. The right call starts at the actual
heap returned by the left. The comparison after both calls selects a
return value, with a tie going to the left. This exercises a nonzero
offset, unequal child sizes, a singleton read, and data-dependent control
after two calls to the same slot.

The acceptance path is `peak_total` in `Peak.lean`, then `measured`
and `execute` in `PeakCompiled.lean`. Keep `peakProgram_correct` in
`PeakProgram.lean`, `peak_bounds` in
`PeakBudget.lean`, and `footprint`, `runs` and `resources` in
`PeakResources.lean` as downstream clients of the same public interfaces.
No change is needed to the typed program, loaded buffer, launch or
compiler price.

## Proposed successful-execution principle

The requested motive type is

```lean
Buffer .nat → Nat → Nat → Heap → Nat → Heap → Prop
```

After its handlers, the eliminator should conclude

```lean
∀ {xs : Buffer .nat} {lo n : Nat} {h : Heap} {v : Nat} {f : Heap},
  Divide.peak xs lo n h = Part.some (.ok v, f) → P xs lo n h v f
```

This is a proposed type, with the invocation equation as major premise.
Use the declared argument order. Expose the following facts or substitute
their definitional equivalents in the generated handler targets.

* At `n = 0`, the result is zero and the final heap is `h`.
* At `n ≠ 0`, `n = 1`, a read `h.read xs lo = .ok v` yields result
  `v` and final heap `h`.
* At `n ≠ 0`, `n ≠ 1`, put `m = n / 2` and `r = n - m` in the
  expressions below. The two call equations and two hypotheses are
  needed in this order.

```lean
eqL : Divide.peak xs lo m h = Part.some (.ok l, k)
ihL : P xs lo m h l k
eqR : Divide.peak xs (lo + m) r k = Part.some (.ok u, f)
ihR : P xs (lo + m) r k u f
```

For `l < u` the target is `P xs lo n h u f`. For `¬ l < u` it is
`P xs lo n h l f`. The generated cases should retain these comparisons
and the actual equations even when a motive ignores the results. A
handler can take the corresponding successful equation as an additional
argument to an induction hypothesis if necessary. Normalize generated
locals, Boolean decisions and the `Nat.div` versus `/` coordinates.
The proof of progress and the array model are outside this principle.

## Semantic motive and independent termination

Fix `a : Array Nat` outside the induction. For a given success the
semantic target is

```lean
xs.Contents h a → lo + n ≤ a.size → f = h ∧ IsPeak a lo n v
```

Leave both premises under the motive so the second hypothesis can use
the observation at `k`. For the singleton, `inside : lo < a.size`
follows from the legal interval. Compare the actual read with
`obs.read inside` using injectivity of `Except.ok`. The existing
`IsPeak.zero` and `IsPeak.singleton` solve the leaves, including the
empty interval at the end. For a split, arithmetic gives
`lo + m ≤ a.size` and `lo + m + r ≤ a.size`. Apply the left hypothesis
first. Its `k = h` transports `xs.Contents h a` to `xs.Contents k a`.
The right hypothesis gives `f = k`. Compose those equalities and use
`IsPeak.append`, `Nat.add_sub_of_le (Nat.div_le_self n 2)` and the
applicable `max_eq_right` or `max_eq_left` for the observed comparison.
The result includes attainment and the upper bound on this interval,
with the entire heap preserved.

Success induction cannot supply the first successful equation. For an
initial integration, `FunctionTotal.iff_eval.mp (peak_total a)` at
`Divide.peak_args xs lo n`, `h` and `⟨obs, bound⟩` already supplies
it. Use only the equation for the measured induction. Test the semantic
lemma independently on an arbitrary success, without assuming the post.

To make the semantic lemma the proof behind `peak_total` itself, keep a
separate well-founded argument proving just

```lean
xs.Contents h a → lo + n ≤ a.size →
  ∃ v f, Divide.peak xs lo n h = Part.some (.ok v, f)
```

The existing `Nat.strong_induction_on` on length generalizes the offset.
Use `Divide.peak_eq`, the legal singleton read and the strict decreases
`n / 2 < n` and `n - n / 2 < n` for `2 ≤ n`. The source proof already
uses `omega` for these. Apply the independently proved semantic lemma
to the first success to recover the observation for the next call.
The comparison of the two returns supplies the final witness.
Combine this existence result with the semantic lemma through
`Divide.peak_total_iff`. This avoids doing the maximum proof twice.
Neither source proof takes a width, step budget or depth premise.

## Measured motive and actual calls

Fix `a`, `w`, `limit`, `cursor`, `width : 2 < 2 ^ w` and
`small : ∀ i (hi : i < a.size), a[i] < 2 ^ w`. For the same kind of
successful equation, the resource target can ignore `v` and `f`.

```lean
xs.Contents h a → lo + n ≤ a.size → xs.length < 2 ^ w →
  Run w limit cursor xs h lo n (work toll n)
```

This leaves each child hypothesis as a family ending in
`ArenaReturns`. Keep the array fixed because `Run` does not determine
the mathematical snapshot. Recover `obs.size_eq` for the index and
midpoint bounds. The singleton needs the observed payload to fit.
Use the read equality above and `small lo inside` if the read solver
cannot connect the two. A source success alone provides no word bound.
In the split use the semantic conclusion on `eqL` to recover
`xs.Contents k a` before applying the right hypothesis.

The current `measured` proof uses strong induction on length and
`arena_measure +calls recursive (peak_total a)`. It can specialize
one general hypothesis at either offset. A generated child hypothesis
instead fixes its own input heap. The first test should use the actual
equations directly in the generated handler.

```lean
have room := depth_half two
arena_measure +calls [(ihL, eqL), (ihR, eqR)]
case budget =>
  refine le_trans ?_ (work_half toll two)
  ram_bound [toll]
```

Here `two : 2 ≤ n` follows from the two negative tests. This is a
planned check. The equations are accepted inputs to `CallEvidence.source`
via the pointwise contract. If a child hypothesis itself requires its
success, pass `ihL eqL` and `ihR eqR` at those positions. This needs no
second case relation or separately supplied intermediate heap. The
same arithmetic should apply to either final comparison.

## Where replay can lose the connection

`arena_measure from success using [ihL, ihR]` in `TraceTactic.lean`
checks the outer program, body and entry. It uses `SourceTrace.extract`
and `MeasureCalls.fromTrace`. Each observed equation is paired with
the offered measurements at its actual call index. The `from` form
requires an explicit list of measurements for calls. Local scanning
belongs to the separate `+calls recursive` form.

An outer equation may have been consumed by `induction … using`.
Even with a retained copy, a second inversion by `TotalWP.call_success`
introduces fresh existential returns and heaps. A fresh left output
`k'` and the handler's `k` are propositionally equal by determinism.
`MeasureCalls.select` compares the measured entry to the reached state
by definitional equality. The predicted first mismatch is the second
child at `⟨Divide.peak_args xs (lo + m) r, k'⟩` versus the right
hypothesis at `⟨Divide.peak_args xs (lo + m) r, k⟩`. The final test on
fresh return values can also split a branch whose decision is already
known in the handler.

Prefer consuming the existing equations once. If direct pairing works,
no new selector is necessary for Peak. If the generic `from` path is
required, reuse the handler's observations or prove equality of both
outputs before substituting them, only after checking identical callee,
arguments and incoming heap. `Exec.deterministic` and the unique
successful `Program.eval` result support that reasoning. Never identify
heaps from unchanged buffer handles. Keep this distinction in a
two-child test even though this particular program ultimately preserves
the entire heap.

## Price, depth and planned controls

`Run` retains `Divide.peakBody`, `Divide.peak_args xs lo n`, input
heap `h`, identical initial and final cursors and `depth n = Nat.clog 2 n`.
`toll` is `body_toll% Divide.program Divide.peakId`. The existing work
is `max 1 (2 * n - 1) * toll`. Use `work_zero` and `work_one` for the
leaves. Both pay the local toll allowance at depth zero. For a split,
`work_half toll two` covers both child works plus that toll. The latter
already includes both invocation and initialization costs.
`depth_half two` covers the larger child depth plus one. No additional
slot is consumed merely because the second call executes later.

To check the connection at body level, use
`ArenaReturns.observe (TotalWP.of_eval_at success) measured` from
`Arena.TotalWalk` and `Verification.Invocation`. The measured post
then identifies the returned value with `v` and the final heap with
`f` from the very equation used for induction, alongside the cursor
and work bound. This is useful because `Run` alone has no explicit
output parameters. The semantic motive can then supply `f = h` and
`IsPeak a lo n v`.

Preserve the existing launch with `FunctionArenaLaunch` at `depth n`.
`price n` remains the compiler's `callSteps` on `work toll n + 2` plus
the final halt. The execution must retain the same heap, `IsPeak`,
cursor and step bound on a single `FunctionArenaExecution`. Keep
`peak_bounds` at `work toll n + 2` and `depth n`. The registered
footprint still reserves the full backing array, even for an empty
interval.

Use an odd length with a nonzero offset, a tie and an empty suffix.
Reject the wrong singleton result, a swapped child, a right measurement
at an unproved heap, a missing child measurement, a missing interval
bound, insufficient depth and a budget omitting the larger child.
Retain `no_launch_oversized_singleton` for the independent width check.
Inspect the generated theorem's type and check axioms on both motives,
the total theorem, `measured` and `execute` after deployment.

This is source inspection and a proposed validation plan only. No Lean
checks or changes to proof files were made at this stage.
