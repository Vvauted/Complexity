# R112 · Contracts at the counted invocation

[Certified.lean](../../../Complexity/Computability/Ram/Compiler/Language/Arena/Measured/Certified.lean)
projects `outcome.evidence` from the existing `source` field of both
`FunctionExecution` and `FunctionArenaExecution`. Hence
`outcome.evidence.post spec input` uses the value and heap of the halted
run. Additional contracts can use the same evidence with their own inputs.
The preloaded [splay launch](../../../Examples/Language/Splay/Compiled.lean)
already obtains its single required postcondition and `Within` together from
`execute_covered_within`. It needs no second projection.

## What is shared

`ArenaReturns.execute_certified_space` opens the returning measurement
once and calls `ArenaExecutionCost.execute_space`. It obtains the postcondition
directly on the resulting execution. The two initialization steps, the
external call and halt are charged once.
The [suffix automaton](../../../Examples/Language/SuffixAutomaton/Execution.lean)
uses `body.returns` and `body.contract` from one measurement. This removes
its separate WP inversion, value and heap transport, cursor chaining
and step arithmetic. It still supplies the domain, measured body, launch,
smaller arena and separation, and simplifies the depth-zero space bound.

`ArenaReturns.execute_certified` specializes the same proof with the
launch's arena and reflexive separation.
The [range update](../../../Examples/Language/SegmentBeats/Execution.lean)
passes `call.total` with the exact entry. The arena branch of `ram_execute` uses
this rule while preserving its range and depth checks. The caller still
justifies the visit bound and enough stack, and uses the existing
`heapAccesses_below` for its address statement. Seeded physical space
counts the input prefix and actual accesses. It does not measure peak
live data or charge unused addresses between the heap region and stack.

## Private controls

WSL stdin checks passed with the built `CallEvidence` import. All four
new theorems reported only `propext`, `Classical.choice` and `Quot.sound`.
At an arbitrary preloaded result, removing the input proof or substituting
the entry heap for the output heap failed. The arena probe checked these
substitutions with independent limits `H` and `heapLimit` before using the
valid launch.

~~~lean
fail_if_success have bad := body.execute_certified_space spec launch input sep launch.arena
fail_if_success have bad := body.execute_certified_space spec launch input le_rfl small
fail_if_success have bad := body.execute_certified spec launch input
obtain ⟨out, result, same, paid, _⟩ := body.execute_certified_space spec launch input sep small
~~~

The bound could not be reused with the two initialization steps removed.
The exact `steps_eq` also rules out paying only `callSteps` without halt.
A separate stdin check of the arena tactic accepted a measured body with
`call.total` and rejected a source contract in place of the measurement.

## Integration

The coordinator reported a successful WSL build in `r112-pair1.log`
through `compiledFromZero`, `SegmentBeats.Initial.run` and `PeakInduction`.
A read-only comparison found matching Lean sources in the Windows and
WSL checkouts for `CallEvidence`, `Certified`, `ReturningPost`,
`ExecuteTactic`, both execution clients, the suffix automaton sequence
and the preloaded splay launch. This build report covers the first three
targets only. The private checks above exercise the preloaded projection.
