/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Sum
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.Input

/-!
# Summing loop costs and bounding the heap separately

[Loop proofs](ComplexityDocs/Verification/Loops.html) ·
[Space](ComplexityDocs/Verification/Space.html)

[Counting visits](##Examples.Language.LoopBudgets) proves a whole scalar
program correct and derives linear time and constant physical space.
[Counting pairs](##Examples.Language.NestedVisits) gives the inner range
a different cost at each outer index. Its proof uses the same partial
sum for the mathematical result and the intermediate word range.

For scalar programs, start with [the input width](ComplexityDocs/Verification/ScalarFootprint.html).
If the index determines all locals and the cursor remains fixed, use
[the local tuple rule](ComplexityDocs/Verification/CountedLocals.html).
[Fragment costs](ComplexityDocs/Verification/FragmentCost.html) can supply
uniform guard and straight-line body prices.

For a counted loop with the same upper bound on every round, use
`ArenaMeasured.while_count`. When the inner loop visits a different number of
items at each outer index, use `ArenaMeasured.while_count_sum`. Both rules ask
for an invariant relating the index to the current locals, heap and cursor.
The guard proof establishes its decision and re-establishes the invariant
after the test. A successful body advances the index by one. A body that may
return early needs `ArenaMeasured.while_wellFounded` instead.

## Price the last test

The active indices are in the half-open interval from `start` to `stop`.
Each normal round contributes its guard, body and ten control steps. A final
false guard and eleven control steps remain even on an empty interval.
The constants come from the existing measured execution rules.
-/

namespace ComplexityDocs.Verification.LoopBudgets

open Ram.LanguageCompiler.StmtCostBound

example (n : Nat) : whileSumBound (fun i => i + 1) (fun i => 2 * i) n n = n + 12 := by
  rw [whileSumBound_self]

-- Dropping the exit test would make the empty interval free.
example : whileSumBound (fun _ => 2) (fun _ => 5) 4 4 = 13 := by
  fail_if_success
    have : whileSumBound (fun _ => 2) (fun _ => 5) 4 4 = 0 := by decide
  decide

/-!
## Use an inner loop bound

A measured inner loop of length `i` can give the outer body a bound of
`a * i + b`. Here the guard costs at most `g`. The caller must justify
these fragment bounds. The summation rule then supplies the polynomial,
including the stopping guard, for every input size.
-/

example (a b g n : Nat) :
    whileSumBound (fun _ => g) (fun i => a * i + b) 0 n ≤
      a * n ^ 2 + (g + b + 10) * n + g + 11 := by
  exact whileSumBound_quadratic _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-!
## Charge physical words once

A loop may revisit the same addresses many times. Supply a
`Program.FootprintBound` with a heap prefix that covers the preloaded
input, temporary allocations and output. Its body proof must actually run
in this prefix. The compiler keeps the stack at the original machine
separator. The space estimate adds a fixed frame reservation for a fixed
call depth. It does not add the unused gap to the stack base.

Below the program has a measured quadratic body and one reserved heap
word at all input widths. Once this premise is proved, `program_footprint`
handles both affine envelopes. Use `TimeSpaceBoundParsed.of_footprint` for
literal budgets and prove the full entry and frame charges fit.
-/

example (p : Complexity.Program Nat Nat) (depth overhead a b : Nat)
    (measured : p.FootprintBound depth overhead (fun n => a * n ^ 2 + b) (fun _ => 1)) :
    p.TimeSpaceOParsed some (fun _ => True) (fun n => n ^ 2) (fun _ => 1) := by
  program_footprint measured =>
    intro raw input parsed _
    cases Option.some.inj parsed

end ComplexityDocs.Verification.LoopBudgets
