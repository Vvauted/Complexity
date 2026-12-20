# R95 · Publishing a fresh-buffer reader at a fixed launch

## Manual proof

I checked a copy of [FreshReaderMeasured.lean](../../../Examples/Language/FreshReaderMeasured.lean) in private WSL scratch with the public `Arena.Measured.Depth` import. Keeping the whole module lets the proof use the private `sampleCharge` unchanged. No wrapper or new measurement was needed.

For arbitrary w, limit, cursor, n, v, depth d, placement, heap and machine input entry, take

```lean
(launch : FunctionArenaLaunch Reader.program Reader.sampleId d limit placement
  (Reader.sample_args n v) heap cursor entry)
(depth : 1 ≤ d) (room : cursor + n ≤ limit)
```

The checked conclusion retains the same launch coordinates and a single outcome.

```lean
∃ outcome : FunctionArenaExecution Reader.program Reader.sampleId d limit placement
    (Reader.sample_args n v) heap entry,
  outcome.value = (if n = 0 then 0 else v) ∧ outcome.cursor = cursor + n ∧
  outcome.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl Reader.program)
    (lowerFunc Reader.program Reader.sampleId) (sampleSteps n + 2) + 1
```

The complete manual body was

```lean
have lengthFits : n < 2 ^ w := launch.arguments .here
have valueFits : v < 2 ^ w := launch.arguments (.there .here)
have measured := (sampleCharge n).property (heap := heap) lengthFits valueFits room
exact ArenaReturns.execute (measured.mono_depth depth) sample_total launch trivial
```

The launch supplies both ranges. The caller still proves space for n new cells and at least one internal frame. The imported constructor's result supports the read on its actual returned heap via the existing replicate observation inside `sampleCharge`. The source contract remains independent of the measurement. The proof needs neither a second execution nor an assumption that the heap is unchanged. `sampleSteps` is the core price. The outer invocation includes two initialization instructions and the final halt.

## Endpoint checks

The same theorem specialized successfully at depth one with limit `cursor + n`, and at depth `d + 1` with limit `cursor + n + spare`. The latter still returns cursor `cursor + n`. At length zero, `launch.arena.cursor_le` suffices and the result is zero with the original cursor. The empty case needed `(0 : Nat)` in the conclusion because the bare literal triggered `OfNat (Value Reader.signatures[↑Reader.sampleId].result) 0`. At length `n + 1` the result is v and the final cursor is `cursor + (n + 1)`.

## Unguarded controls

Each of these six changes gave an ordinary Lean type mismatch.

| Change | Actual mismatch |
| --- | --- |
| Launch at depth zero | The measurement requires depth 1 where the launch requires 0. |
| Omit allocation room | `launch.arena.cursor_le` gives `cursor ≤ limit` where `cursor + n ≤ limit` is required. |
| Claim an unchanged cursor at arbitrary n | The measured endpoint is `cursor + n` where `cursor` is required. |
| Start the measurement at zero | Its cursor pair is `0, 0 + n` where `cursor, cursor + n` is required. |
| Use another heap | The measured entry contains `heap := other` where `heap := heap` is required. |
| Supply a measurement for another word width with its own range proofs | The measured width is `other` where the launch requires w. |

An additional direct attempt to omit the final halt reached the default 200000 heartbeat limit at `whnf`. I excluded that run as evidence. After taking the actual outcome and abstracting the common `callSteps` expression as `subtotal` in both the goal and `paid`, Lean reported `out.result.steps ≤ subtotal + 1` where `out.result.steps ≤ subtotal` was requested. This checks that the published bound cannot simply be reused at the smaller price. It makes no exact-cost claim.

## Validation and remaining work

The complete positive file passed without warnings under the exclusive WSL slot 2 lock, `LEAN_NUM_THREADS=1 lake env lean -j2`, with the pinned public imports. Scratch `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound` for `sample_execute`, `sampleCharge`, `sample_total`, `sampleSteps_affine`, `sampleFootprint`, `sampleResources`, `exactRoom`, `spareRoom`, `emptyInput` and `positiveInput`.

The proposed `ram_execute launch using (sampleCharge n).property, sample_total` should remove the two argument projections, explicit measurement specialization, depth lift and final application. It must preserve the room and depth obligations above. This stage checks the manual route only. No public Lean file was changed.

## First ExecuteTactic check

I added the public `Arena.Measured.ExecuteTactic` import to the private copy and replaced the manual body with exactly `ram_execute launch using (sampleCharge n).property, sample_total`. The launch has arbitrary d with `depth : 1 ≤ d` and `room : cursor + n ≤ limit`. The measurement has concrete internal depth 1. The unchanged positive goal above failed at the tactic, before any ordinary premise was reported.

```text
Driver.lean:74:2: error: unknown metavariable `?[anonymous]`
PANIC at Lean.Expr.mvarId! Lean.Expr:1005:14: mvar expected
```

A candidate cause is the original `instantiateBody` condition `if depth.isMVar && !(← depth.mvarId!.isReadOnly)`. An explicit outer check would guard the monadic lookup on a concrete depth. The failed run and its dependent declarations are excluded from validation. The manual result is unchanged. I reported the error and left the driver and public reader untouched.

Four unguarded mismatches fail before that lookup. I supplied `(cursor := 0)`, `(heap := other)`, `(w := other)` with separate word range facts, and `(limit := limit + 1)` to the measurement in turn. Each reported “measurement does not match the program, entry, width, limit or cursor of this launch” and printed the differing coordinate. The launch still specified `w limit`, the original heap and `cursor`. These controls use the public WSL driver in isolation. A successful matching entry, depth, room and returned cursor still require the corrected build.

## Corrected driver and publication

The unchanged scratch target passed after the coordinator fixed the concrete depth lookup. I added the `Arena.Measured.ExecuteTactic` import and `sample_execute` to [FreshReaderMeasured](../../../Examples/Language/FreshReaderMeasured.lean). Its entire proof is

```lean
ram_execute launch using (sampleCharge n).property, sample_total
```

The driver supplies the two argument ranges, specializes the existing private measurement to the actual heap, width, limit and cursor, lifts depth, and applies the independent total contract. The author supplies the launch, `1 ≤ d` and `cursor + n ≤ limit`. The result, final cursor and instruction formula are identical to the manual check. There is no new helper and no change to the original measurement, reservation or asymptotic proof.

All seven unguarded negative checks reported the intended failure on the corrected build. Depth zero left `1 ≤ 0` under “launch depth”. Removing room left `cursor + n ≤ limit` under “measurement premise”. Requesting the original final cursor printed the actual conjunction with `outcome.cursor = cursor + n`. The wrong entry cursor, heap, width and larger limit each reported the measurement mismatch with the actual and expected coordinates. No timeout or panic occurred.

I copied the final Windows module to private WSL slot 2 and appended only scratch checks. The full file and the four boundary cases passed without warnings under the same exclusive lock and settings. A further check used `as out post last paid` to retain one execution, prove `out.value = v` and `cursor < out.cursor` when `0 < n`, and reuse `paid` unchanged. All ten axiom checks listed above plus `positiveGrowth` printed only `propext`, `Classical.choice` and `Quot.sound`. The shared build remains with the coordinator.
