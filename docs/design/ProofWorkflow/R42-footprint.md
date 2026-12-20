# R42 fixed-placement footprint

## Carryover and design

The local compiler already bounds a measured call's physical reads and
writes. A typed result records its body time and total steps. The new
`Within` proof retains the invocation at the certified depth, and the
series can keep that proof on each selected call. Both space modules
are opt-in. They depend only on the library.

## Proof work and author costs

`Within.measured` identifies the measured body count by uniqueness of
`bodyTime`. The call bounds rewrite the recorded total once with
`steps_eq`. No second realization, cost bound or runner comparison is
required. A client can use `evidence.heapAccesses_card_le` directly.

The union ranges only over actual calls. Its membership lemma uses
`History.steps_eq` to identify the outcome without reconstructing a
launch. A single injection into the address interval counts repeated
words once. With `keep := fun _ _ _ _ result => result.Within depth`,
use `history.heapAccesses_card_le kept` or
`history.heapAccesses_below kept member`. For a prefix `le : n ≤ count`,
use `(history.take le).heapAccesses_card_le (fun i hi => kept i
(Nat.lt_of_lt_of_le hi le))`.

The earlier R41 consumer supplied a private measured-call proof, rebuilt
the current input, ranges and realization in the union proof, and supplied
its own cardinality injection. These three tasks leave the client. No
runtime savings are claimed. The client still proves each launch and
selects a common allowance. For varying depths, `evidence.mono_depth le
capacity` uses the algorithm's depth comparison and larger capacity.
No private algorithm adapter occurs in either space module. Host input
loading and exact live storage remain outside the bound.

## Validation

Both modules compiled on the first locked WSL check with pinned Lean
and no Lean warnings. The coordinator confirmed both shared builds.
Separate scratch stdin checks of all eight theorems with `#print axioms`
reported only `propext`, `Classical.choice` and `Quot.sound`.

A generic scratch consumer passed the retained predicate directly from
`exists_history_with` to the cardinality bound, checked the prefix
expression above, and proved the zero prefix touches no words. A second
consumer checked that capacity alone and a direct application at a
different depth both fail with `fail_if_success`. The same address goal
closed after `mono_depth` with the larger capacity. No unexpected proof
failures or remaining local obligations. Application builds and wider
regression tests belong to the coordinator.
