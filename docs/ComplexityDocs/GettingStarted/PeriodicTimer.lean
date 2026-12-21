/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Automation

/-!
# Reading a periodic timer

After 125 seconds, a timer with a 60-second period reads 5. We can prove
the formula for every positive period, then reuse it for a clock that
counts seconds within a minute.

The input consists of two natural numbers. `program%` selects the entry
whose behavior and resource use we study throughout this example.
-/

namespace ComplexityDocs.GettingStarted.PeriodicTimer

open Complexity.Program

source_program Timer where
  def read (elapsed : Nat) (period : Nat) : Nat := do
    return elapsed % period

def timer : Complexity.Program (Nat × Nat) Nat := program% Timer.read

/-!
## What does the reading mean?

The reading lies inside one period. Adding back some number of whole
periods recovers the elapsed time. A zero period would make the first
condition impossible for every output.
-/

def periodic (x : Nat × Nat) : Prop := 0 < x.2

def offset (x : Nat × Nat) (result : Nat) : Prop :=
  result < x.2 ∧ ∃ q, x.1 = x.2 * q + result

example : offset (125, 60) 5 := ⟨by decide, 2, rfl⟩

theorem correct : timer.Correct periodic offset := by
  program_correct Timer.read using fun x h =>
    ⟨Nat.mod_lt x.1 h, x.1 / x.2, (Nat.div_add_mod x.1 x.2).symm⟩

/-!
## How much does it cost?

The number of completed cycles can grow arbitrarily large. The compiled
function computes the remainder on words, so its instruction count stays
bounded independently of that number. The word width can grow with the
input. Constant space here counts words.

`function_budget%` derives a static cost and nesting certificate for the
selected function. `of_staticBudget` combines it with the preceding total
correctness theorem and checks the range and storage obligations.
-/

def budget := function_budget% Timer.program Timer.readId

theorem resources :
    timer.TimeSpaceOParsed some periodic (fun _ => 1) (fun _ => 1) :=
  TimeSpaceOParsed.of_staticBudget correct budget

/-!
## Specialize the input domain

The parsers `some` leave the input and output unchanged. Convert the raw
correctness proof once, then use the same implication about inputs for
both specializations. The second proof retains the original growth
functions. A tighter bound would require a new estimate.
-/

def minute (x : Nat × Nat) : Prop := x.2 = 60

theorem positive (x : Nat × Nat) (h : minute x) : periodic x := by
  change x.2 = 60 at h
  change 0 < x.2
  rw [h]
  decide

theorem minute_correct : timer.CorrectParsed some some minute offset := by
  have parsed := correctParsed_some_some.mpr correct
  exact CorrectParsed.mono parsed positive (fun _ _ _ h => h)

theorem minute_resources :
    timer.TimeSpaceOParsed some minute (fun _ => 1) (fun _ => 1) :=
  TimeSpaceOParsed.mono_valid resources positive

/-!
`minute_resources.runs_correct minute_correct` gives the result and both
inequalities for a single execution at every admitted word width.
For a partial decoder and a cost that depends on a decoded field, see
[Expanding a run](ComplexityDocs/GettingStarted/Resources.html).
-/

end ComplexityDocs.GettingStarted.PeriodicTimer
