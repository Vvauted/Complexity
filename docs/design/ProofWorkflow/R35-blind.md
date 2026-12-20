# R35 independent admission review

## Design and scope

The independent reviewer used the frozen reservation and admission modules
and the public series definitions. The coordinator owns integration. The
25/25/20/15/10/5 planning weights are a reference across rounds. This check
focuses on reusing local facts, capacity arithmetic and diagnostics.

Use a natural model starting at 3 with limit 10. Swap the first two requests
in a batch containing two temporary and two permanent reservations. Keep the
pointwise condition and the growth law fixed. Check entry legality directly
in the negative case because a sufficient bound can overestimate demand.

| Requests in order | Entry use plus request peak | Final model | Legal |
| --- | --- | --- | --- |
| borrow 7, keep 4, borrow 3, keep 2 | 10, 7, 10, 9 | 9 | yes |
| keep 4, borrow 7, borrow 3, keep 2 | 7, 14, 10, 9 | 9 | no |

## First failure and repair

In `BatchAdmission.admit`, replacing the two-line application with

```lean
  apply ArenaSeries.Legal.of_reservation positive (Nat.le_refl 3) room
```

failed at `room` on the first check and again on a separate stdin replay.
Lean expected `?m.50 3 + (summarize ?m.51 rs).peak ≤ ?m.52`. The numeral 3
does not specify how to measure an arbitrary later model. Naming
`(used := id) (inv := fun s => 3 ≤ s)` sufficed. Lean inferred the request
predicate, reservation map and limit. Show these named arguments at the
first call site in future admission documentation.

## Author effort and checks

For a fixed four-element list, unfolding `Legal` and simplifying with the
transition law is already short, as the rejection proof illustrates.
For arbitrary lists that approach requires carrying the invariant, splitting
the peak at each head and moving the tail bound to the successor model.
`Legal.of_reservation` handles all three induction steps. The guide defines
two lists and one admission predicate, assumes one plan transition equation,
and spends five proof lines on the general rule and three on its concrete
application. No private adapter or client induction. The author still chooses
the measure and invariant, proves local admission, preservation and growth,
and checks positivity and initial headroom. Exact growth supports the
counterexample. An upper bound alone would allow a smaller successor.

Direct WSL checks in the isolated r35-blind cache passed in order for
`Reservation.lean`, `Series/Admission.lean` and `BatchAdmission.lean`,
each using the shared lock, one Lean process, `LEAN_NUM_THREADS=1` and
`lean -j2`. A separate locked stdin import with `#print axioms` reported
only `propext` and `Quot.sound` for `Legal.of_reservation`, `admit`,
`early_legal` and `late_rejected`. No aggregate build.

This proves conditional model admission only. The final model of a rejected
list is a fold, with no corresponding run supplied. A useful next check would
use a model that sometimes releases retained space and prove only the growth
inequality, then connect admitted steps to real session states separately.
