/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.LinkedListAllocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls

/-!
# Measuring two allocating calls

[Returning from an allocating call](ComplexityDocs/Verification/ReturnCall.html) ·
[Native lists](ComplexityDocs/Verification/Lists.html)

To build `first :: second :: values`, the generated `prependPair` calls
`prepend second values` and passes the returned root to `prepend first`.
Both calls reuse one stack level. Each leaves a new three-word node in
the arena, so the second starts three words beyond the initial cursor.

## Reuse the constructor measurement

`prepend_ready_cost` already supplies a returning execution, its readiness
and its exact core cost. Package those same witnesses as `ArenaReturns`.
The final `le_rfl` uses the exact count as an upper bound.
-/

namespace ComplexityDocs.Verification.MeasuredCalls

open Complexity.Language Complexity.Language.Examples.LinkedList Ram.LanguageCompiler
open NativeConstruction

variable {w limit cursor : Nat} {heap : Heap} {tail : Option (NodeRef .nat)}

/-- Reuse the exact constructor execution with its three-word cursor advance. -/
theorem prependMeasured {head : Nat} (positive : 0 < w)
    (fits : head < 2 ^ w) (room : cursor + 3 ≤ limit) :
    ArenaReturns Source.program w limit 1 (Source.program.body Source.prependId)
      ⟨Source.prepend_args head tail, heap⟩ cursor (cursor + 3) prependBodySteps := by
  obtain ⟨run, ready, cost⟩ := prepend_ready_cost head tail heap positive fits room
  exact ⟨_, _, _, _, run, ready, cost, _, rfl, rfl, le_rfl⟩

variable {first second : Nat} {values : List Nat}

/-!
## Match each call at its own heap and cursor

Give `arena_measure +calls` pairs of a measurement and a source contract.
The driver selects a pair at the reached call. Both pairs below use
`prependMeasured`. Their mathematical inputs differ. The first result
represents `second :: values` in the returned heap, exactly what the next
contract requires. The generated `prepend_refines` supplies this fact.

The driver uses positive width to check the initial optional node tag.
The first call supplies the range of its returned root. The two failed
attempts pin the next call to a stale heap or cursor. The working proof
lets the driver infer both. Reflexivity verifies the two head values
and compares the inferred price with the published core bound.
-/

/-- Two nodes extend the arena by six words, even when the tail is shared. -/
theorem pairMeasured
    (observed : (Representation.list .nat).Rel values tail heap)
    (positive : 0 < w) (firstFits : first < 2 ^ w) (secondFits : second < 2 ^ w)
    (room : cursor + 6 ≤ limit) :
    ArenaReturns Source.program w limit 2 (Source.program.body Source.prependPairId)
      ⟨Source.prependPair_args first second tail, heap⟩ cursor (cursor + 6) prependPairBodySteps := by
  fail_if_success
    arena_measure +calls
      [(prependMeasured, prepend_refines (second, values) trivial),
       (prependMeasured (heap := heap), prepend_refines (first, second :: values) trivial)]
  fail_if_success
    arena_measure +calls
      [(prependMeasured, prepend_refines (second, values) trivial),
       (prependMeasured (cursor := cursor), prepend_refines (first, second :: values) trivial)]
  arena_measure +calls
    [(prependMeasured, prepend_refines (second, values) trivial),
     (prependMeasured, prepend_refines (first, second :: values) trivial)]
  all_goals rfl

/-!
## Check the price

Each call initializes its own body. The last term returns the optional
node reference. The existing `prependPair_execute` theorem also accounts
for the outer invocation and halt. The source theorem `prependPair_correct`
uses no resource bound.
-/

example : prependPairBodySteps =
    let charge := callCost Source.program Source.prependId (prependBodySteps + 2)
    charge + (charge + (2 * fieldCount (.option (.node .nat)) + 2)) := rfl

end ComplexityDocs.Verification.MeasuredCalls
