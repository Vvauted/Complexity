/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ParsedTimeSpace
import Complexity.Computability.Ram.Compiler.Language.Program.Input

/-!
# Programs over input and output sequences

[Correctness guide](ComplexityDocs/Verification.html) · [Manual](ComplexityDocs.html)

A program's external format need not be the mathematical structure used to state
its specification. For example, a program can receive a sequence of numerical
input tokens while its postcondition concerns a graph described by that sequence.
The implementation may scan the tokens directly or construct its own data
structures. It need not materialize the specification's graph record or lists.

## Keep the original mathematical statement

Fix input and output parsers as part of the interface, independently of the
implementation. For a program from raw inputs to raw outputs,
`program.CorrectParsed parseInput parseOutput valid post` says:

- whenever the raw input parses to a legal mathematical input,
- the actual program terminates successfully on that raw input,
- its actual output parses to an answer satisfying the original postcondition.

This is the existing total-correctness interface on raw values:
`correctParsed_iff_correct` states the equivalence. No second evaluator or
runtime parser primitive is introduced. The mathematical parser is not a free
callback available to the implementation, and its decoded object is not added
to the initial heap.

The interface author must show that the format covers every intended instance.
One standard argument supplies a fixed encoder and proves that parsing its
result returns each legal input. `CorrectParsed.on_encoded` then obtains an
actual successful output for that instance. Without such coverage, a parser
that rejects all inputs would make correctness vacuous. The output parser
should describe the required external answer format, not repair a candidate's
answer or compute the solution on its behalf.

## Charge the same computation

`program.TimeOParsed parseInput valid growth` applies the existing
`TimeOOn` interface to accepted raw inputs, using the mathematical input to
state the growth expression. Actual reads, runtime parsing, working allocations
and output construction remain instructions of the selected program. A source
that constructs the mathematical representation must pay for that construction;
a source using another representation need not construct it at all.

Correctness remains independent of a time budget. `TimeOParsed.runs_correct`
combines the two proofs into a bound and decoded postcondition for the same
actual RAM execution, at every admitted word width. Admission uses the fixed raw
input representation, not extra decoded objects or candidate-selected advice.
The mathematical size expression affects the theorem, not runtime inputs.

## Publish time and space together

Import [`Complexity.Program.ParsedTimeSpace`](##Complexity.Program.ParsedTimeSpace).
Start with a single raw invocation. A proof of
`program.RunsWithin raw w t s` supplies a successful `program.Execution` at
width `w` with at most `t` instructions and `s` physical words. Given such an
execution, use `execution.runsWithin timed spaced` with the two inequalities.
Given a joint proof `run`, `run.mono ht hs` enlarges its two caps
independently. Both operations keep the same input, width and execution.

For an unbounded input family use
`TimeSpaceOParsed.of_affine overhead timeSlope timeBase spaceSlope spaceBase`.
The callback sees the raw input, decoded input, parsing equality, legality,
width and admission proof. Its two caps are
`timeSlope * timeGrowth input + timeBase` and
`spaceSlope * spaceGrowth input + spaceBase`. Supply the five constants once
for the whole family. A target can be zero, including on an empty payload.
The execution must still meet the corresponding cap there.

Prove the bounds at **every** width `w` satisfying
`timeWidth overhead raw (timeGrowth input) ≤ w`. Only the raw representation
and declared time target set this scale. Use `width_le_timeWidth` to reuse
a proof at the raw-input scale.
For other envelopes, `TimeSpaceOParsed.of_runs` takes the pointwise proof
and two mathlib `IsBigO` proofs against the identity on natural sizes.

For concrete caps use `TimeSpaceBoundParsed.of_runs`. Its callback must prove
`width 0 raw ≤ wordWidth` **and** the joint run at that exact width.
`width_le_of_word_bounds` reduces admission to bounds on the raw word count,
every raw word and one numerical inequality. A short input can still contain
an arbitrarily large word. `TimeSpaceBoundParsed.mono` reuses an existing
proof on a smaller domain if each new cap covers the old one there.
Both joint contracts accept the independent `CorrectParsed` proof through
`bounds.runs_correct correct` to identify the answer on the bounded run.

### A length-prefixed array

The parser `payload` checks a length header and observes the remaining words
as a list `xs`. Encoding `xs` as `(xs.length :: xs).toArray` always works.
The array reserves `xs.length + 2` words including the header and arena
cursor. Suppose `run` supplies a successful execution on each accepted input
in at most `steps` instructions whenever `width overhead raw ≤ w`. Each instruction touches
at most one more word. The helper `payload_run` uses
`execution.runsWithin_of_steps timed` to obtain the space cap
`xs.length + 2 + steps`. For a sharper [space proof](ComplexityDocs/Verification/Space.html)
use `execution.runsWithin` directly.

With `open Complexity.Program`, this proof gives constant time and space
linear in the payload length, even when the payload is empty.

```lean
refine TimeSpaceOParsed.of_affine overhead 0 steps 1 (2 + steps) ?_
intro raw xs parsed _ w admitted
have hw := (width_le_timeWidth overhead raw 1).trans admitted
simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_assoc] using
  payload_run run parsed hw
```

Now fix a width and bound both the length and each payload word by `limit`.
The header also fits this value bound. The example's `payload_width` applies
`width_le_of_word_bounds` with word count at most `limit + 1` and the numerical
width check `fits`. The same `payload_run` now gives the literal caps
`steps` and `limit + 2 + steps`.

```lean
refine TimeSpaceBoundParsed.of_runs ?_
intro raw xs parsed legal
have hw := payload_width parsed legal fits
refine ⟨(width_mono_overhead (Nat.zero_le _) raw).trans hw, ?_⟩
exact (payload_run run parsed hw).mono (Nat.le_refl _) (by omega)
```

The examples share a hypothesis giving actual timed executions. They check
the parser and resource arithmetic. The implementation still needs to prove
that hypothesis, including successful termination and machine capacity.

## State the input boundary

Numerical word tokens and decimal text bytes are different interfaces. At a
word-token boundary, whitespace handling and decimal conversion by an external
driver are outside the program. At a byte-text boundary, the source must perform
and pay for the required text parsing. Likewise, returning output tokens does
not itself account for an external printer's decimal formatting or transport.
These modules do not supply a streaming driver or an executable I/O adapter.

For interaction, expose only the current request and retain the actual state
between calls. A specification may observe a full history, but supplying future
requests or hidden feedback as a raw initial sequence would change the problem.
Use the [session interface](ComplexityDocs/Verification/Sessions.html) for that
causal boundary.
-/

namespace ComplexityDocs.ParsedPrograms

open Complexity.Program

private def payload (raw : Array Nat) : Option (List Nat) :=
  match raw.toList with
  | [] => none
  | n :: xs => if n = xs.length then some xs else none

example (xs : List Nat) : payload (xs.length :: xs).toArray = some xs := by
  simp [payload]

private theorem words_of_payload {raw : Array Nat} {xs : List Nat}
    (parsed : payload raw = some xs) : raw.toList = xs.length :: xs := by
  cases words : raw.toList with
  | nil => simp [payload, words] at parsed
  | cons n ys =>
    simp only [payload, words] at parsed
    split at parsed
    · rename_i count
      rw [count, Option.some.inj parsed]
    · contradiction

private theorem payload_width {raw : Array Nat} {xs : List Nat} {limit overhead wordWidth : Nat}
    (parsed : payload raw = some xs)
    (legal : xs.length ≤ limit ∧ ∀ value ∈ xs, value ≤ limit)
    (fits : (overhead + 1) * (Nat.log2 (limit + 1 + limit + 2) + 2) ≤ wordWidth) :
    width overhead raw ≤ wordWidth := by
  refine width_le_of_word_bounds (lengthBound := limit + 1) (valueBound := limit) ?_ ?_ fits
  · change raw.size ≤ limit + 1
    rw [← Array.length_toList, words_of_payload parsed, List.length_cons]
    exact Nat.succ_le_succ legal.1
  · change ∀ value ∈ raw.toList, value ≤ limit
    rw [words_of_payload parsed]
    intro value member
    rcases List.mem_cons.mp member with rfl | present
    · exact legal.1
    · exact legal.2 value present

variable {program : Complexity.Program (Array Nat) Nat} {overhead steps : Nat}
variable (run : ∀ raw xs, payload raw = some xs → ∀ w, width overhead raw ≤ w →
  ∃ depth, ∃ execution : program.Execution raw w depth, execution.result.steps ≤ steps)
include run

private theorem payload_run {raw : Array Nat} {xs : List Nat} {w : Nat}
    (parsed : payload raw = some xs) (admitted : width overhead raw ≤ w) :
    program.RunsWithin raw w steps (xs.length + 2 + steps) := by
  obtain ⟨depth, execution, timed⟩ := run raw xs parsed w admitted
  have cursor : RamInput.cursor raw = xs.length + 2 := by
    change raw.size + 1 = _
    rw [← Array.length_toList, words_of_payload parsed, List.length_cons]
  simpa only [cursor] using execution.runsWithin_of_steps timed

example : program.TimeSpaceOParsed payload (fun _ => True) (fun _ => 1) List.length := by
  refine TimeSpaceOParsed.of_affine overhead 0 steps 1 (2 + steps) ?_
  intro raw xs parsed _ w admitted
  have hw := (width_le_timeWidth overhead raw 1).trans admitted
  simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_assoc] using
    payload_run run parsed hw

example (limit wordWidth : Nat)
    (fits : (overhead + 1) * (Nat.log2 (limit + 1 + limit + 2) + 2) ≤ wordWidth) :
    program.TimeSpaceBoundParsed payload
      (fun xs => xs.length ≤ limit ∧ ∀ value ∈ xs, value ≤ limit)
      wordWidth (fun _ => steps) (fun _ => limit + 2 + steps) := by
  refine TimeSpaceBoundParsed.of_runs ?_
  intro raw xs parsed legal
  have hw := payload_width parsed legal fits
  refine ⟨(width_mono_overhead (Nat.zero_le _) raw).trans hw, ?_⟩
  exact (payload_run run parsed hw).mono (Nat.le_refl _) (by omega)

end ComplexityDocs.ParsedPrograms
