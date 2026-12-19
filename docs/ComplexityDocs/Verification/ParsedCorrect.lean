/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Input
import Complexity.Program.ParsedCorrect
import Complexity.Program.Syntax

/-!
# Proving correctness through fixed parsers

[Parsed programs](ComplexityDocs/Verification/ParsedPrograms.html) ·
[Correctness guide](ComplexityDocs/Verification.html)

A cursor stores position `i` as the word `i + 1`. Advancing it adds one to
the word. Can we promise that the result names one of four slots?

## Start with the raw words

Import [`Complexity.Program.ParsedCorrect`](##Complexity.Program.ParsedCorrect)
to reuse a raw contract. With `Complexity.Program.Syntax` and
`open Complexity.Program`, the proof for two identity parsers takes two lines.

```lean
rw [correctParsed_some_some]
program_correct Cursor.advance using fun _ => rfl
```

The rewrite keeps the input restriction `word ≤ 4`. In the other direction,
`correctParsed_some_some.mp unchanged` recovers the raw contract for reuse.
-/

namespace ComplexityDocs.Verification.ParsedCorrect

open Complexity.Program

source_program Cursor where
  def advance (word : Nat) : Nat := do
    return word + 1

def advance : Complexity.Program Nat Nat := program% Cursor.advance

private theorem unchanged :
    advance.CorrectParsed some some (fun word => word ≤ 4)
      (fun word output => output = word + 1) := by
  rw [correctParsed_some_some]
  program_correct Cursor.advance using fun _ => rfl

private theorem raw_correct :
    advance.Correct (fun word => word ≤ 4) (fun word output => output = word + 1) :=
  correctParsed_some_some.mp unchanged

/-!
## Interpret the input

Zero is reserved. Every position has an encoding, and a successful parse
determines the word. With `some` on the output side, we can state the result
directly in words. Start with `refine CorrectParsed.of_correct_some raw_correct ?_ ?_`.
The first goal uses the parse equation and the legal range together to prove
`word ≤ 4`. The second rewrites `output = word + 1` to `output = i + 2`.
-/

private def position : Nat → Option Nat
  | 0 => none
  | i + 1 => some i

example (i : Nat) : position (i + 1) = some i := rfl

private theorem word_eq {word i : Nat} (parsed : position word = some i) :
    word = i + 1 := by
  cases word with
  | zero => contradiction
  | succ n => exact congrArg Nat.succ (Option.some.inj parsed)

example : advance.CorrectParsed position some (fun i => i < 4)
    (fun i output => output = i + 2) := by
  refine CorrectParsed.of_correct_some raw_correct ?_ ?_
  · intro word i parsed legal
    rw [word_eq parsed]
    exact legal
  intro word i parsed _ output result
  rw [result, word_eq parsed]

/-!
## Decode the returned word

The output format accepts words 1 through 4. Starting at a position below 3
leaves room for one advance. The second goal of `CorrectParsed.of_correct`
asks for an answer, a successful parse of the returned word and the desired
property. This argument must work for every output allowed by the raw
postcondition. Here `result` tells us exactly which word to decode.
-/

private def slot (word : Nat) : Option Nat :=
  if word ≤ 4 then position word else none

example : advance.CorrectParsed position slot (fun i => i < 3)
    (fun i answer => answer = i + 1) := by
  refine CorrectParsed.of_correct raw_correct ?_ ?_
  · intro word i parsed legal
    rw [word_eq parsed]
    omega
  intro word i parsed legal output result
  refine ⟨i + 1, ?_, rfl⟩
  rw [result, word_eq parsed, slot, if_pos (by omega)]
  rfl

/-!
## What happens at the last slot?

Position 3 is encoded by 4. The source returns 5, which `slot` rejects.
`Returns.unique` forces any proposed decoded result to use that very word.
Even the postcondition `True` cannot make this input succeed.
-/

example : ¬ advance.CorrectParsed position slot (fun i => i < 4) (fun _ _ => True) := by
  intro correct
  obtain ⟨output, answer, returned, decoded, _⟩ := correct 4 3 rfl (by decide)
  obtain ⟨word, actual, result⟩ := raw_correct 4 (by decide)
  rw [returned.unique actual, result] at decoded
  contradiction

end ComplexityDocs.Verification.ParsedCorrect
