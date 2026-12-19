# R33 guide review

[Checked chapter](../../ComplexityDocs/Verification/ArenaSeries.lean)

## Design and division of work

The series modules own the execution chain, amortized induction and physical
cover. The chapter tests the public boundary from an author's local launch
and execution. Concrete program verification and independent application
review belong to the other R33 workstreams.

The planning reference assigns 25% to heap and frame reasoning, 25% to
fact reuse, 20% to contracts, 15% to control flow, 10% to resource bounds
and 5% to diagnostics and documentation. This chapter focuses on reusing
the same execution across contracts and resource bounds because a separate
existential for each would lose the connection between them.

## Author effort

Previously a client chaining changing placements would have to carry the
returned state through the suffix, combine step totals and frame maxima,
cancel intermediate potentials and cover the union of accessed addresses.
In `batch`, one constructor packages depth, launch, outcome and reply.
`run_amortized` handles the schedule. Both `source` and `seeded_card_le_max`
consume its one run. There is no private induction or adapter.

The client still proves independent source correctness and totality,
initial representation, legality at each updated model, launch safety,
execution, reply, preservation on the returned memory, local potential
inequality and frame allowance. For a preloaded input claim the client
must identify the seed and justify its coverage and address extent.
The bound includes distinct touched words and admitted frame capacity.
It says nothing about exact live storage, input loading or driver I/O.

## Checks and limits

In the private WSL scratch, direct locked `lean -j2` checks passed in order
for Series, Amortized, Space and the chapter. The first chapter check
flagged an unnecessary `simpa` in the negative proof. Rechecking with
`simp at impossible` passed cleanly. Separate stdin axiom checks found
`propext` and `Quot.sound` for both theorems, plus `Classical.choice` for
`batch`.

`sparseSeed` proves that the singleton at address 7 violates the extent
premise when its cardinality is substituted. This refutes that premise,
without claiming that every such numerical footprint bound fails.
`batch` checks abstract composition. No concrete execution is asserted.

A useful next check is a pair of requests where the first allocates and
the second reads through the returned placement. Track which launch facts
the second request can recover directly from the first postcondition.
