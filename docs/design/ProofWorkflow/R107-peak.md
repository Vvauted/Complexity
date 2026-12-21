# R107 Two motives for one successful maximum query

## Design and ownership

[PeakInduction.lean](../../../Examples/Language/PeakInduction.lean)
uses the existing `Divide.peak`, maximum lemmas, measured body type
and compiler prices. The client owns the mathematical proofs and
execution checks. The coordinator owns theorem generation, integration
and builds. The [application plan](R106-peak.md) identified the heap
between the two children as the critical point of reuse.

## What the generator gives the author

Both proofs start with `induction success using Divide.peak.induct_eval`.
The four handlers correspond to zero length, a singleton read, a strict
right win and a left win including equality. Each split handler gets
two invocation equations and their hypotheses. The first returns an
intermediate heap `k`. The second starts at `k` with the advanced offset
and the complementary length. The actual returned values, comparison
and outgoing heap are already in the handler. No client relation,
branch dispatcher, local tactic or per-call adapter was needed.

* `peak_of_success` leaves the contents and interval bound under the
  motive. The left hypothesis yields `k = h`, so the original observation
  can be transported to the right hypothesis. The author identifies
  the singleton read, composes the heap equalities and applies
  `IsPeak.append` and the appropriate maximum equation.
* `peak_terminates` still opens `Divide.peak_eq` and uses length induction.
  It needs the legal singleton read, `half_lt`, `sub_half_lt`, both
  child intervals and the comparison to construct a successful return.
  It uses only the heap projection of `peak_of_success` on the left.
  `peak_total_by_induction` then recovers the original contract without
  requiring a word width, price or stack bound.
* `measured_of_success` replaces the earlier length induction for
  measurement. Both measured hypotheses already have the correct
  offsets, lengths and heaps. The author recovers the observation at
  `k` from the first equation, then gives
  `arena_measure +calls [(ihL, first), (ihR, second)]` the two pairs.
  There is no need to extract a second source trace or appeal to a
  total contract for either call. Width, payload fit, interval bounds,
  `depth_half` and `work_half` remain explicit. The compiler supplies
  the local toll and call costs.
* `execute_by_induction` obtains one success from the termination proof,
  passes it to both the measurement and `ram_execute`, and uses the
  semantic motive on that success. Its conclusion includes the source
  equation at the machine outcome's value and heap, the maximum,
  unchanged heap and cursor, and the original instruction bound.

Peak previously used strong induction twice and had no private visit
type to remove. The new proof still names the generated hypotheses by
position and repeats the read-to-array identification in both motives.
The measurement tactic walks the body to justify the compiled charges.
The two terminal comparisons share a proof script but generate separate
proof obligations. A mutable program must independently justify what
holds on its intermediate heap.

## Checks

The checked examples reject a wrong singleton value and show a
successful empty call beyond the end where the interval specification
is false. On length three, omitting the larger child's work or sizing
the stack from the smaller child fails the respective recurrence.
These inequalities concern the chosen budgets, without claiming tight
machine lower bounds. In each split handler `fail_if_success` checks
the premature use of the old observation, a missing right measurement
and swapped measurement/equation pairs.

A private probe used the standard array-prefix input for
`#[9, 5, 2, 5]`. The query at offset one of length three returned five
and the empty suffix returned zero, both on the original heap. This
covers an odd split with equal maxima and excludes a larger cell
outside the interval. The left tie decision is visible in the generated
handler even though the equal values alone cannot distinguish it.

Additional private checks joined the exact returned value and final
heap to the body measurement via `ArenaReturns.observe` and recovered
the previous `FunctionWorkDepth` shape via `ram_from_measurement`,
including `work toll n + 2` and `depth n`. On a singleton storing
`2 ^ w`, source termination and `no_launch_oversized_singleton` hold
together.

## Validation record

All client checks used private WSL standard input with two Lean threads
under the slot 1 lock. The initial cold import reported
`Unknown constant Complexity.Language.Examples.Peak.Divide.peak.induct_eval`
at both inductions. With the coordinator's temporary self-alias in
the probe only, the complete file and controls passed. The generated
principle and all five public theorems reported only `propext`,
`Classical.choice` and `Quot.sound`. The old `peak_total`, `measured`,
`execute`, `peak_bounds` and `no_launch_oversized_singleton` had the
same dependencies in the existing compiled modules.

After the frontend exposed `Induction.publish`, the existing imported
Peak module still failed the name lookup. A fresh single-input probe
with the imports collected first and the unchanged declarations from
`Peak.lean`, `PeakCompiled.lean` and `PeakInduction.lean` in order
passed without any manual alias (exit 0). The same six axiom checks
passed. This validates fresh declaration and use in one module. The
coordinator's rebuild must still check publication across imported
modules. No shared builds or changes to existing clients were made.

Follow-up — [the integration build](R107.md#integration) passed
using the rebuilt producer and no temporary aliases.
