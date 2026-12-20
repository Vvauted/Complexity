# R95 · A range update at its fixed launch

## Contract and driver input

Keep [Visit.executeAt](../../../Examples/Language/SegmentBeats/Execution.lean)
and its complete conclusion. The two supplied terms are `run.measured`
and `chmin_total run`. Both use the same `Visit` and the exact generated
`Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap` on heap `h`.
Only expose the abbreviation `Run` far enough to see `ArenaReturns`.
There is no need to inspect the recursive proof, the generated body or
the value of `toll`.

* The launch fixes `Beats.program`, `Beats.chminId`, width `w`, limit,
  placement, initial cursor, arguments, heap and machine entry. Retain
  its capacity, rootedness and arena proof. `ram_arguments using
  launch.arguments` projects four strict view-length bounds and six
  strict scalar bounds for `p lo hi ql qr cap`. Build `Fits t w` by
  constructor and assumption. `launch.two_lt_wordBound` proves
  `2 < 2^w` from physical capacity.
* The algorithm supplies `B ≤ 2^w`. The measured depth is `d + 1`,
  including the terminal helper level. Widen to the reserved `height + 1`
  by `ArenaReturns.mono_depth` using `Nat.succ_le_succ depth` or
  `omega`. The launch does not establish `d ≤ height`.
* `chmin_total run` requires exactly the tuple and heap equalities, both
  reflexive here. The measured core allowance is `toll * n` and the last
  cursor is the incoming cursor. `ArenaReturns.execute` yields the same
  outcome's value and heap equalities, cursor equality and step bound.
  `price n` is definitionally the compiler's `callSteps` at
  `toll * n + 2` plus the halt. `out.heapAccesses_below` covers
  `storage limit height`, including the outer frame. Neither the price
  nor the access cover needs new arithmetic.

## Private application and controls

The complete original target passed using the public execution theorem.
One proof explicitly typed the widened `Run`. Another supplied
`ArenaReturns.mono_depth (run.measured …) (by omega)` directly to
`ArenaReturns.execute`. Lean inferred the fixed coordinates from the
launch with no private adapter or explicit `limit` and `cursor` arguments.
The remaining repetition is projecting ranges, grouping the four fields,
supplying the scalar proofs, weakening depth and applying the exact
specification. The planned invocation in private scratch is

```lean
ram_execute launch using run.measured, chmin_total run as out post same paid
exact ⟨out, post, same, paid, fun _ member => out.heapAccesses_below member⟩
```

An initial `omit` control left section evidence available to tactics.
With explicit `clear width` and `clear depth` in separate probes, the
only residual goals after projecting all arguments and trying arithmetic
were respectively `B ≤ 2 ^ w` and `d + 1 ≤ height + 1`.

Two independently justified measurements used `w + 1` or `cursor + 1`
with every other coordinate unchanged. Both guarded execution attempts
were rejected. Separate unguarded diagnostics each reported an
application type mismatch at the measured argument. The expected type
fixed width `w`, cursor `cursor` and depth `height + 1`, leaving only
the final cursor and price to infer. This checks the actual boundary
even for a program that preserves its cursor.

The private WSL checks used pinned imports and the exclusive slot 2 lock
with `LEAN_NUM_THREADS=1` and `lean -j2`. The positive range and guarded
fixed-launch proofs passed. Scratch `#print axioms` for `fixed`, `checked`,
`Visit.measured`, `chmin_total` and `ArenaReturns.execute` gave only
`propext`, `Classical.choice` and `Quot.sound`. The driver invocation
awaits publication. No public Lean proof was modified in this phase.

## First driver check

The private copy of the whole module replaced the argument tactic import
with `Arena.Measured.ExecuteTactic` and used the proposed command above.
At `Execution.lean:102:2` the first diagnostic was
`unknown metavariable ?[anonymous]`, followed by
`PANIC at Lean.Expr.mvarId! Lean.Expr:1005:14: mvar expected`.
The measured depth is `d + 1`. In `instantiateBody` the condition
`depth.isMVar && !(← depth.mvarId!.isReadOnly)` contains a lifted action
that can run before the Boolean test. A nested guard was suggested to
the coordinator. The failing declarations are excluded from validation.
No local workaround, driver edit or public migration was made at this point.

## Fixed driver and migration

After the coordinator guarded the depth metavariable access, the same
complete private module passed without warnings. The Windows source
now imports `Arena.Measured.ExecuteTactic` and uses the two lines above
in `Visit.executeAt`. Its source matched the passing private copy, apart
from the scratch axiom commands. The statement, launch and helper APIs,
compiler charges and `Visit.execute` remain unchanged.

The command handled all ten argument ranges, the four-field `Fits`
record, the literal bound, depth widening and the exact source input.
The author still supplies the visit, algorithm bound, depth inequality,
launch and independent total specification. The final line keeps the
same execution for the physical address guarantee. There is no private
adapter in the migration.

Six unguarded private driver controls produced the expected diagnostics.

| Change | Rejected obligation |
| --- | --- |
| Clear the algorithm width proof | Measurement premise `B ≤ 2 ^ w` |
| Clear the depth proof | Launch depth `d + 1 ≤ height + 1` |
| Reserve only `d` levels | Launch depth `d + 1 ≤ d` |
| Specialize the measurement at `w + 1` | Launch expects `w` |
| Start the measurement at `cursor + 1` | Launch expects `cursor` |
| Use a total specification for another visit on `other` | Source precondition `h = other` |

The checks ran serially in private WSL slot 2 under the exclusive lock
with the pinned public imports, `LEAN_NUM_THREADS=1` and `lean -j2`.
The positive `Execution.lean` check exited successfully. Its scratch
`#print axioms` for `Visit.executeAt`, `Visit.execute`, `Visit.measured`
and `chmin_total` each reported only `propext`, `Classical.choice` and
`Quot.sound`. The failures in `DriverControls.lean` and
`OneFrameShort.lean` were logical mismatches with no heartbeat failures.
