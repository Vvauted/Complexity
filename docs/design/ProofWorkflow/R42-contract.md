# R42 launch contracts

The existing launch combines source totality, feasibility and a conditional
cost bound. The range-preserving route restricts a depth certificate to this
launch and derives feasibility from the program's range proofs. The old
conclusions exposed the postcondition and total instruction bound, leaving
the invocation depth existential in the result.

## Evidence path and author work

* `launch.execute_le_within specification realizable timeBound input` passes
  the existing readiness and price implications to
  `FunctionRealizable.execute_le_within`.
* `launch.execute_le_within_of_rangePreserving specification bodies nesting timeBound input`
  uses the same range and depth argument once, then calls the first interface.
  Both return `⟨outcome, property, bounded, evidence⟩`. The projections
  `evidence.capacity` and `evidence.invocation` refer to the launch depth and
  the invocation ending at `outcome.sourceFinish`. Neither implies an address
  bound on its own.
* The original names discard only the last proof. Their declarations and
  default arguments are preserved. The two files grow by 28 and 30 lines
  including the repeated public signatures and documentation. Each legacy
  proof is one unpack and one repack. No new private adapter or import.
* A caller needing this evidence changes the entry point and binds one more
  proof. There is no caller-side reconstruction of feasibility, second
  execution witness or duration comparison for that purpose. The single-call
  layer still proves the time comparison. Clients still supply the launch,
  source and cost contracts, feasibility or range and depth proofs, and any
  input implications the defaults cannot solve. Footprint reasoning and
  concrete client measurements are separate work.

## Fixed budgets

The initial launch changes left a gap for `OfferSeries`. Its fixed budget
wrapper discarded the evidence. `budget.execute_covered_within launch
specification input` now constructs realizability once from the call-closed
range proof and forwards it to `launch.execute_le_within`. The whole-program
`budget.execute_within` specializes that route using `.of_all bodies`.
Both preserve the original range tactics, capacity default and `budget.steps`.
The allowance is the launch depth even when capacity is proved by inequality.
The two old wrappers project the first two facts about the same outcome.
The budget module grows by 38 lines with no additional private proofs.

The Windows `OfferSeries` call uses `lowerBudget.execute_within` with its
original launch, totality and input. It binds `kept` alongside the postcondition
and cost, then passes it directly to the series. This saves the client from
unpacking the fixed budget or duplicating the range-to-realization argument.
The mutable cell observation, index, width and launch obligations remain.

## Validation

Windows source comparison confirmed unchanged legacy statements and identical
parameter lists including all automatic proofs. The first public dependency
check found the new single-call interface pending. After publication, all
three assigned modules compiled on their first locked WSL Lean checks against
the shared pinned imports. No local proof failures occurred.

Separate scratch clients checked both launch routes with inferred defaults,
reassembled the evidence from its fields and rejected direct reuse at
`depth + 1`. The budget client exercised both old and both new names with
explicit range proofs and inferred capacity. The application author's
`OfferSeries` call exercises automatic range inference in the public build.
The coordinator owns application builds. Scratch `#print axioms` for all eight
entry points reported only `propext`, `Classical.choice` and `Quot.sound`.
The coordinator confirmed successful public builds of the base launch
modules and FunctionBudget. This closes the contract assignment.
