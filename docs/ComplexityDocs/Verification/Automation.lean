/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.AffineEnvelope

/-!
# Choose a tactic by goal

[Manual](ComplexityDocs.html) · [Worked example](ComplexityDocs/GettingStarted/Resources.html)

Import `Complexity.Program.Automation` for all tactics on this page.
The smaller imports below let you load only what a proof needs.

## Which facts can I reuse?

* After a write, `source_path +access` uses the contents and an index
  bound to obtain the new heap. For a second view, give `heap_frame` the
  write effect and a separation proof. A handle can keep its identity while
  its contents change. See [source paths](ComplexityDocs/Verification/SourcePath.html)
  and [heap observations](ComplexityDocs/Verification/FrameAutomation.html).
* Between two calls, prove the next precondition on the heap returned by
  the first call. If you have a proof about the body, use
  `TotalWP.call_of_body` or `ArenaMeasured.call_of_body` to lift it to a
  call. See [body contracts](ComplexityDocs/Verification/BodyContracts.html).
* For a loop with a data-dependent number of iterations, share the
  invariant, transition and rank between `RankedLoop.total` and
  `RankedLoop.measured`. The [halving example](ComplexityDocs/Verification/RankedLoop.html) also
  accounts for the last guard evaluation.
* If you already have a successful source call, use the generated
  `induct_eval` or `induct_cert` principle when available. To establish
  success for all inputs, `FunctionTotal.verify_evidence` asks for descent
  and a legal input at each recursive call. See
  [source induction](ComplexityDocs/Verification/SourceInduction.html).
* For a narrower input domain, specialize a parsed correctness proof
  with `CorrectParsed.mono` and a resource bound with
  `TimeSpaceOParsed.mono_valid`. The [periodic timer](ComplexityDocs/GettingStarted/PeriodicTimer.html)
  uses the same implication twice.

## A call in a source program

Import `Complexity.Program.ParsedResources`. For array reads and initialized
allocations, use `open scoped Complexity.Program.ArrayCertificates`. Prove
the inputs fit, the current heap contains the data you will read and enough
capacity remains for allocations. For a preloaded `Array Nat`, use
`program_array_input h [0, 1]` with `h : Program.width overhead xs ≤ w`
to derive the range and initial capacity facts for two zero-default reads.
Each reservation starts at the initial cursor.

* Use `program_wrapper_cost` if a bound on the callee suffices.
* Use `program_wrapper_measured` if later calls depend on a value or heap
  returned by an earlier call. Follow it with `all_goals program_cost_arith`
  for arithmetic involving fixed call charges.
* If no certificate matches, check the current state at the call. An
  observation of the original array may be stale after a write. Give an
  explicit hint in brackets or [register a theorem](ComplexityDocs/Verification/RegisteredCalls.html)
  for the new operation. For an opaque operation budget, add a proved
  equation to `program_cost_simps`.

## A parsed input or output

The [payload length example](##Examples.Language.Payload) uses two partial
decoders. Bytes must form whole units and a valid packet must include
the header. The proof `allowed` establishes the precondition of the raw
program from these two facts. Both proof paths can reuse it.

* `CorrectParsed.of_correct raw allowed decode_result` proves that the
  actual result decodes to a valid answer. If the output parser is
  `some`, use `CorrectParsed.of_correct_some`. When both parsers are
  `some`, `rw [correctParsed_some_some]` exposes a `Correct` goal.
* `program_footprint shape using allowed` uses the same input restriction
  to publish a measured footprint. For a body bound the corresponding
  syntax is `program_resources measured using allowed`.

See [parsed correctness](ComplexityDocs/Verification/ParsedCorrect.html)
and [input eligibility](ComplexityDocs/Verification/Eligibility.html).

## A uniform bound for every decoded input

Given a [body certificate](##Complexity.Program.BodyBound), use
`program_resources measured =>` followed by the parser rewrites. This fits
separate affine bounds for the body cost and the initial cursor plus that
cost. For a narrower space target use a direct address bound instead.
For a fixed width, apply [TimeSpaceBoundParsed.of_body](##Complexity.Program.TimeSpaceBoundParsed.of_body)
and prove the literal budgets including invocation charges.

The numerical step is available independently with
`import Complexity.Analysis.AffineEnvelope`. In the first example the
coefficient may depend on `k`. It must work for every `n` and `m`, including
zero. The local comparison supplies the relationship between the two sizes.
-/

namespace ComplexityDocs.Verification.Automation

example (k : Nat) :
    ∃ a b : Nat, ∀ n m : Nat, m ≤ 2 * n + 1 →
      max (k * m) (n / 2 + 3) ≤ a * n + b := by
  program_envelope

example : ∃ a b : Nat, ∀ n : Nat, 5 * (n + 1) ^ 2 + 3 ≤ a * (n + 1) ^ 2 + b := by
  program_envelope

example : ∃ a b : Nat, ∀ x y : Nat, x = y → x + 2 ≤ a * y + b := by
  program_envelope =>
    intro x y same
    rw [same]

/-!
The tactic cannot choose a coefficient after seeing the input. In particular,
a circular local estimate gives no way to absorb a variable at size zero.
-/

example : True := by
  fail_if_success
    have : ∃ a b : Nat, ∀ n : Nat, n * n ≤ a * n + b := by program_envelope
  fail_if_success
    have : ∃ a b : Nat, ∀ n : Nat, n ≤ n → n ≤ a * 0 + b := by program_envelope
  trivial

end ComplexityDocs.Verification.Automation

/-!
## A growth comparison along a filter

For a mathlib `IsBigO` goal, import `Complexity.Analysis.Asymptotics.Growth`
and use [growth_bound](ComplexityDocs/Verification/Growth.html). This step
can use eventual estimates. A pointwise resource contract still has to cover
small inputs.

## A heap observation or a physical word bound

* After a source write, import `Complexity.Language.Heap.Automation` and try
  [heap_frame](ComplexityDocs/Verification/FrameAutomation.html).
  Use `heap_frame_steps` to inspect missing separation or contents proofs.
* To bound physical space, import
  `Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation`.
  Give [ram_footprint](ComplexityDocs/Verification/Footprint.html) the
  execution cuts and a shared address cover. Include the input reservation
  and reads even if the program never writes. Repeated visits to one word
  occupy one address.
-/
