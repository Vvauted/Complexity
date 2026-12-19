/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ExpandRun

/-!
# Expanding a run

[Getting started](../GettingStarted.html) · [Complete example](##Examples.Language.ExpandRun)

A packet contains a count and a value. The program expands one packet into an
array. The packet `#[3, 7]` yields `#[7, 7, 7]`. The packet `#[0, 7]` still has
two input words and produces an empty array. A packet with a missing value is
outside the format.

Open `Examples/Language/ExpandRun.lean` and run
`lake build Examples.Language.ExpandRun`. Use the following four declarations
as stopping points. Each has a different proof obligation.

## 1. Specify the format before reasoning about the code

`decode` maps the raw array to an optional pair. [roundtrip](##Complexity.Examples.ExpandRun.roundtrip)
shows how to encode every pair. This direction matters because a parser that
always failed would also make a universal correctness statement easy to prove.
The converse lemma in the example recovers the exact packet from a successful
parse. For formats that admit several encodings, prove only the facts common
to those encodings.

## 2. Prove the answer without a resource hypothesis

The two calls to `getD` and the allocation belong to `Expand.run`.
`program% Expand.run` selects that entry as a `Complexity.Program`. The proof
of [correct](##Complexity.Examples.ExpandRun.correct) first uses
`program_correct` to identify its output on raw arrays. After applying the
parser lemma, the raw expression has precisely the requested count and value.
The fixed output parser `some` accepts the returned array unchanged.

## 3. Keep the first read when pricing the allocation

The first read determines the amount of work in the last operation.
If a proof quantifies over an arbitrary return value at the first call, there
is no uniform price for the allocation that follows. Instead, use
`ArenaMeasured.with_call_bound` to carry the observed value, heap, cursor
and the bound for that call together. Pass these certificates in program order to
`program_wrapper_measured`. At the final arithmetic goal,
`program_wrapper_steps` replaces each call to a concrete entry with its
variable work plus the fixed charge computed from that entry. The example
uses `omega` to check the resulting inequality. A read from the original input can use
`RamInput.array_getD_measured`. After mutation, establish the necessary contents
in the current heap before reusing a read theorem.

The size of the output can greatly exceed the number of words in the packet.
`RamInput.array_reserve_getD` derives capacity from the actual input word
scale. The allocator also needs the count and the initial value to fit the
chosen word. Separating these goals helps distinguish a missing range proof
from a missing bound on fresh memory.

## 4. Publish both bounds for the same run

[resources](##Complexity.Examples.ExpandRun.resources) uses
`TimeSpaceOParsed.of_measured`. Give the maximum call depth, the width overhead
needed by the body, and a body budget on *raw* inputs. Show that budget is
bounded by an affine function of the time target. For space, compare the
initial cursor plus the body budget against the space target. The rule adds
the compiled outer call and halt costs, supplies code and stack capacity,
and fixes all coefficients before seeing any input. At count zero, the
constant terms still pay for the input reservation and the calls.

This last space estimate charges at most one new word per instruction and
can be loose. To show a smaller footprint for a long computation, supply
a direct bound on the addresses touched, then use
`TimeSpaceOParsed.of_runs`. With a fixed machine width and literal budgets,
use `TimeSpaceBoundParsed.of_runs` and prove admission on every legal input.
[byte_resources](##Complexity.Examples.ExpandRun.byte_resources) reuses the same
body proof for counts and values up to 255. The declared caps are 5,000 steps
and 5,003 physical words at width 64. It proves capacity separately, rewriting
the length of the linked code to a sum of component sizes before reduction.
See [parsed programs](../Verification/ParsedPrograms.html) for both paths.

## Inspect the guarantees

The checks below run when this page builds. The final example applies the
correctness contract to a real encoded input. To inspect the combined execution
theorem in the editor, use `#check resources.runs_correct correct` in this namespace.
-/

namespace Complexity.Examples.ExpandRun

example : decode #[0, 7] = some (0, 7) := rfl
example : decode #[3] = none := rfl
example : decode #[3, 7, 9] = none := rfl

example : expand.Returns #[3, 7] #[7, 7, 7] := by
  obtain ⟨ys, answer, returned, decoded, expected⟩ := correct _ _ (roundtrip 3 7) trivial
  obtain rfl := Option.some.inj decoded
  rw [expected] at returned
  exact returned

example : expand.Returns #[0, 7] #[] := by
  obtain ⟨ys, answer, returned, decoded, expected⟩ := correct _ _ (roundtrip 0 7) trivial
  obtain rfl := Option.some.inj decoded
  rw [expected] at returned
  exact returned

end Complexity.Examples.ExpandRun
