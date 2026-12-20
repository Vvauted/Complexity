# R68 two stores and a later read

## Real consumer and plan

Use the existing `Examples.Language.LastStore` program and public
`Arena.Measured.ReturnStep` module in isolated WSL scratch. Compare
`arena_return_step +access` alone with one determined read proved by
`heap_frame`. Keep all three heaps and the original cursor. Separate
tests cover fixed locations and arbitrary overlapping descriptors.

The source is `Ops.probe xs ys i j k u v`. Its evidence has the form

```lean
first  : initial.write xs i u = .ok middle
second : middle.write xs j v = .ok finish
before : initial.read ys k = .ok old
```

The measured goal uses `Ops.probeBody` and the generated `Ops.probe_args`
at `initial`, depth zero and identical entry and exit cursors. The core
price is

```lean
writeCodeSize + 2 + (writeCodeSize + 2 + (readCodeSize + (2 * fieldCount .nat + 2)))
```

Adding initialization once gives `probeBudget.price.val` by `rfl`. Both
descriptor lengths, both stored values and the selected result must
fit the same width. No compiler charge or range premise was dropped.

## Where the existing tools stop

With the two writes, the earlier read, disjoint views and all fits,
`+access` alone reaches `tail.tail`. The target is a read followed by a
return at `finish`, with remaining price
`readCodeSize + (2 * fieldCount .nat + 2)`. The actual entry has the
original locals passed through the intermediate state. No author
reconstruction of those locals is needed. The complete proof is

```lean
have current : finish.read ys k = .ok old := by heap_frame
arena_return_step +access
```

The same proof works on one view with `i ≠ k` and `j ≠ k`.
For a hit through another descriptor, supply the common object,
the equality of absolute offsets and the valid reader with a legal
index. For the first store with `i ≠ j`, `heap_frame` proves the read
of `u` through the intervening miss. For a last-store hit, the initial
validity alone left exactly `ys.Valid middle` under `heap_frame_steps`.
The existing transport suffices even when both writes hit.

```lean
have current : finish.read ys k = .ok v := by heap_frame using [valid.write first]
arena_return_step +access
```

## Unknown overlap and the actual source result

A separate checked `measured_probe` starts with the two original contents,
three array bounds, two view length fits and the widths of `u`, `v`
and `b[k]`. It constructs each store by `Contents.write_exists`, the
second on the updated array. It proves both writes, the direct source
equation returning the selected value at `finish` and the measured body.
The same final read serves `simp [source_eval, first, second, current]`
after opening `Ops.probe_eq` and also serves `+access`.

The selected value is `v` on the second hit, otherwise `u` on the first
hit, otherwise `b[k]`. Both tests use pairs of object and absolute offset.
Splitting the two tests without projecting their equalities failed on
both hits. The successful proof of the final read uses these branches.

```lean
split
· rename_i hit
  heap_frame using [right.valid.write first, Prod.mk.inj hit]
· split
  · rename_i hit
    heap_frame using [right.valid, Prod.mk.inj hit]
  · heap_frame using [right.read hk]
```

After `arena_return_step +access`, the read and return each left the
same conditional value below `2 ^ w` in `tail.tail.fits` and
`tail.tail.body.fits`. The single line `all_goals split_ifs <;> assumption`
closed them from the three candidate ranges. This repeats the case
analysis for width, without creating any additional heap observations.

## Controls and checks

- No separation or coordinate fact was available after clearing `apart`.
  The old successful read and its width did not frame through possible
  hits. On a proven last hit with `old ≠ v`, the earlier value still
  failed, and the proof using `v` passed.
- Removing the second write blocked both the frame proof and, in a
  separate check retaining the final read, the measured pass.
  The direct diagnostic showed `tail` at `middle` with the second
  store, read and return still charged. Both unsupported old-value
  claims above failed directly at `heap_frame`.
- Clearing the selected old value's range or the reader descriptor fit
  blocked the disjoint path even with the final read supplied.
- With an explicit witness goal `∃ width, ArenaReturns …`, the pass left
  the original first store at `initial` with `?width`, although all
  observations and fits at `w` were available. Selecting `w` then allowed
  the identical command to finish.

Run in isolated WSL scratch `agents/r68-chain` with the pinned public
imports, exclusive slot 1, `LEAN_NUM_THREADS=1` and `lean -j2`.
Scratch `#print axioms` on the four fixed paths, the general overlap
proof, the two rejection harnesses and `measured_probe` reported only
`propext`, `Classical.choice` and `Quot.sound` in successful files.
The freshness harness warned about hypotheses used only by negative
checks. An early same-view probe accidentally asked for a read through
`ys` while the actual arguments used `xs` twice. It failed at framing
and at the remaining read. The corrected same-view probe passed.

## Recommendation before the public frame mode

Keep the ordinary `have` for this consumer. It names just one final
read, works backwards over both writes and is reusable for the source
equation. A new mode could avoid spelling out that read in a measured-only
path with a determined candidate. The actual work here is establishing
which cell wins, transporting validity and supplying the width evidence.
No manual machine coordinates or per-store frame lemmas were needed.
An opt-in elsewhere should require the existing frame proof at the
actual heap and restore the goal if the candidate fails.

## Retest with the public r68-valid build

Each measured-only proof below now ends with just
`arena_return_step +access +frame`. All retain the actual two writes,
the relevant descriptor lengths and both payload fits. None supplies
an intermediate validity proof, final read or private adapter.

| Path | Additional input evidence | Selected result |
| --- | --- | --- |
| Disjoint views | Initial read, its range and `xs.Disjoint ys` | `old` |
| Same view, two misses | Initial read, its range, `i ≠ k` and `j ≠ k` | `old` |
| First hit followed by a miss | Initial reader validity and index bound, common object, `xs.offset + i = ys.offset + k`, `i ≠ j` | `u` |
| Last hit | Initial reader validity and index bound, common object and `xs.offset + j = ys.offset + k` | `v` |

The last case also passed with `ys.Contents initial b` and `k < b.size`
in place of validity and the descriptor index bound. It requires no
distinction between the write indices. Plain `+access` still stopped
at the disjoint read. The same core price and the equality
`bodyPrice + 2 = probeBudget.price.val` passed by reflexivity.

The result column records the cell selected by the location premises.
`ArenaReturns` itself existentially quantifies the return value. A
separate last-hit control supplied an older successful read and
`old ≠ v`. The stale equation at `finish` failed directly at
`heap_frame`, while the measured proof passed without any fit for
`old`. Removing the hit coordinate blocked the measured proof.

Direct negative runs on the disjoint path showed the following leaves.

| Withheld evidence | Residual |
| --- | --- |
| Separation, with no alternative coordinate facts | `tail.tail` at the final read |
| Returned old value's range | `old < 2 ^ w` at both `tail.tail.fits` and `tail.tail.body.fits` |
| Reader length fit | `ys.length < 2 ^ w` at `tail.tail.bufferFits` |
| Second write | `tail` at the second store |
| Second stored value's fit | `v < 2 ^ w` at `tail.valueFits` |

With an open width the original sequence remained at `initial` with
`?width`. Choosing `w` let the same command finish.

For the joint source and resource proof, keep the ordinary `have current`.
The checked `measured_probe` still shares one conditional read across
the source equation and `+access`. Its hit branches now need only
`heap_frame using [Prod.mk.inj hit]` from the existing contents,
including the last hit after the first write. The two misses still use
`heap_frame using [right.read hk]`. The three outcome ranges remain
explicit. This keeps the actual value available to the source proof.

The four fixed paths, stale-candidate and open-width controls, contents
variant and joint proof passed in the same isolated slot 1 setup.
Scratch `#print axioms` on all eight reported only `propext`,
`Classical.choice` and `Quot.sound`. No unexpected acceptance or
rejection was observed.
