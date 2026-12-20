# R101 — the bisection coefficient

**Driver status.** No integration blocker. The new coefficient passed
the complete module, the definitional equality check and the two-child
comparison. Expected negative diagnostics were `error: failed` at
`ram_bound [toll]` for `x + toll`, `toll` and `x + y + toll - 1`. Omitting
the second measurement gave `no pair for Divide.peakId on heap` followed
by `first and peak_total a: measurement does not apply at this heap, width, limit, cursor or body`.

## Integration

`Divide.peakBody` has two recursive calls and no other callee. The term
`body_toll% Divide.program Divide.peakId` therefore takes no helper list.
Each child contributes its invocation and initialization to the local
charge. The two recursive body prices still come from `ih` at the actual
subintervals. The author still supplies `depth_half`, `work_half`, the
singleton read and the original width and array obligations.

`PeakCompiled.lean` imports `Arena.Measured.BodyToll`. Neither `toll`
nor `measured` refers to `layer` or `layer_le`. All three arithmetic
leaves in `measured` use `ram_bound [toll]`. The original `layer`
interface remains available. The `change` in `layer_le` checks compatibility
and scratch `example : toll = (layer 0 0).val := rfl` passed. Public
signatures, the recurrence, launch premises and final execution statement
are unchanged.

## Validation

The private positive control measured the real recursive branch under
`2 ≤ n` with the two separate child proofs and closed `x + y + toll`.
With only `x + toll`, stopping before `ram_bound` exposed just
`case budget`. Its left side contained both
`callCost Divide.program Divide.peakId (x + 2)` and
`callCost Divide.program Divide.peakId (y + 2)`, plus the comparison
and return maximum. Thus the missing payment was tested after both
calls, with their input and depth obligations discharged.

The final Windows module compiled privately with the pinned WSL
imports, unchanged limits, `LEAN_NUM_THREADS=1` and `lean -j2` under
the exclusive slot 1 lock. A private copy of `PeakBudget.lean` also
passed against that object, changing only its import path for the
private check. Scratch `#print axioms` listed only `propext`,
`Classical.choice` and `Quot.sound` for the positive control,
`layer_le`, `measured`, `price_linear`, `execute` and `peak_bounds`.
No shared build or public downstream edit.
