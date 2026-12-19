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
is no uniform price for the allocation that follows. This example opens
`Complexity.Program.ArrayCertificates` with `open scoped`. The tactic
`program_wrapper_measured` can then select a certificate at each call and
carry its return value, heap, cursor and cost to the next one. Use
`program_wrapper_measured [certificate]` to prioritize a particular theorem.
See [registering operations](../Verification/RegisteredCalls.html) for custom calls.

After the calls, `program_cost_arith` simplifies the operation costs with
proved equations, expands the fixed charges with `program_wrapper_steps`
and runs `omega`. A read from the original input can use
`RamInput.array_getD_measured`. After mutation, establish the necessary contents
in the current heap before reusing a read theorem.

The size of the output can greatly exceed the number of words in the packet.
`program_array_input h [0, 1]` uses the width proof `h` to supply the
initial argument ranges, the word bounds for both fields and the capacity
facts from `RamInput.array_reserve_getD`. Each reservation starts at the
initial cursor. After allocating one array, prove the remaining capacity
at the new cursor before allocating another.

## 4. Publish both bounds for the same run

[resources](##Complexity.Examples.ExpandRun.resources) uses the same
[`BodyBound`](##Complexity.Program.BodyBound) as the fixed-width theorem.
The certificate names the maximum call depth, required width overhead and
body budget on *raw* inputs. Write `program_resources measured =>` and use
the parser equation to expose the cost in terms of the decoded input.
The block is run twice, once for time and once for the initial cursor plus
body cost. The tactic fits independent affine envelopes. In this example
the intercept for space includes three extra words, even at count zero.

The proof rule supplies code and stack capacity for the chosen depth and
adds the outer call and halt charges. The coefficients are fixed before the
input. If the body has an eligibility condition, apply
[`TimeSpaceOParsed.of_body`](##Complexity.Program.TimeSpaceOParsed.of_body)
and show that every legal packet meets it. This separates domain assumptions
from the two size estimates. For an input whose execution needs the extra
word width derived from its declared time target, use
`TimeSpaceOParsed.of_measured` directly.

This last space estimate charges at most one new word per instruction and
can be loose. To show a smaller footprint for a long computation, supply
a direct bound on the addresses touched, then use
`TimeSpaceOParsed.of_runs`. With a fixed machine width and literal budgets,
use `TimeSpaceBoundParsed.of_body` and prove admission on every legal input.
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
