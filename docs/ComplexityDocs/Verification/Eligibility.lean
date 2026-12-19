/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.Program.ScalarFootprint

/-!
# Publishing a bound on eligible inputs

[Scalar footprints](ComplexityDocs/Verification/ScalarFootprint.html) ·
[Loop budgets](ComplexityDocs/Verification/LoopBudgets.html)

Suppose a packet stores a zero-based index and the specification numbers
slots from one. A legal slot is at most four. The program squares the raw
index. Its square fits at the base width on this domain, even though the
next index would overflow at its minimum width.
-/

namespace ComplexityDocs.Verification.Eligibility

open Complexity

private def slot (raw : Nat) : Option Nat := some (raw + 1)

private theorem allowed (raw input : Nat) (parsed : slot raw = some input)
    (legal : input ≤ 4) : raw < 4 := by
  rw [← Option.some.inj parsed] at legal
  exact legal

source_program Square where
  def run (n : Nat) : Nat := do
    return n * n

def square : Complexity.Program Nat Nat := program% Square.run

example : 4 * 4 = 2 ^ Program.width 0 (4 : Nat) := by decide

/-!
`FootprintBound.of_nat_on` introduces the raw eligibility proof immediately
after the input. Check the four minimum widths, then use monotonicity for
every larger admitted width. The proof still pays for the multiplication
and reserves one heap word for the allocator.
-/

private theorem base : ∀ i : Fin 4, i.val * i.val < 2 ^ Program.width 0 i.val := by decide

private theorem squareFits {n w : Nat} (small : n < 4) (admitted : Program.width 0 n ≤ w) :
    n * n < 2 ^ w :=
  (base ⟨n, small⟩).trans_le (Nat.pow_le_pow_right (by decide) admitted)

private theorem measured :
    square.FootprintBound 0 0 (fun _ => 8) (fun _ => 1) (fun n => n < 4) := by
  apply Program.FootprintBound.of_nat_on
  intro n small w admitted fits
  have productFits := squareFits small admitted
  ram_source_arena_step
  decide

/-!
Both publication tactics accept `using allowed` where the proof has type
`∀ raw input, parseInput raw = some input → valid input → eligible raw`.
The default proof cannot establish the index restriction. The comparisons
are constant here, so neither tactic needs preparation.
-/

private theorem footprint :
    square.TimeSpaceOParsed slot (fun i => i ≤ 4) (fun _ => 1) (fun _ => 1) := by
  fail_if_success program_footprint measured
  program_footprint measured using allowed

private theorem resources :
    square.TimeSpaceOParsed slot (fun i => i ≤ 4) (fun _ => 1) (fun _ => 1) := by
  have body : square.BodyBound 0 0 (fun _ => 8) (fun n => n < 4) := by
    intro n small w admitted
    have fits : n < 2 ^ w := by simpa using Program.nat_pow_lt_word admitted
    have productFits := squareFits small admitted
    ram_source_arena_step
    decide
  fail_if_success program_resources body
  program_resources body using allowed

/-!
## Prepare the comparisons separately from eligibility

For input-dependent budgets, use `=>` to relate the raw cost to the parsed
size in each comparison. A `BodyBound` also charges the initial cursor in
the space comparison. A `FootprintBound` already includes it in the heap
prefix and can keep space constant while the time envelope grows.
-/

private theorem cursor (n : Nat) : Program.RamInput.cursor n = 1 := rfl

variable (p : Complexity.Program Nat Nat) (a b : Nat)

example (body : p.BodyBound 0 0 (fun n => a * (n + 1) + b) (fun n => n < 4)) :
    p.TimeSpaceOParsed slot (fun i => i ≤ 4) id id := by
  program_resources body using allowed =>
    intro raw input parsed _
    simp only [Option.some.inj parsed, cursor]

example (body : p.FootprintBound 0 0 (fun n => a * (n + 1) + b) (fun _ => 1)
    (fun n => n < 4)) :
    p.TimeSpaceOParsed slot (fun i => i ≤ 4) id (fun _ => 1) := by
  program_footprint body using allowed =>
    intro raw input parsed _
    cases Option.some.inj parsed

/-!
## Unrestricted certificates

At twice the base width, `of_nat` handles the same square for all inputs.
Once the client accepts every slot, `allowed` no longer suffices. Use the
unrestricted certificate and omit `using`, with or without a preparation block.
-/

private theorem unrestricted : square.FootprintBound 0 1 (fun _ => 8) (fun _ => 1) := by
  apply Program.FootprintBound.of_nat
  intro n w admitted fits
  have productFits := Program.nat_sq_lt_word admitted
  rw [pow_two] at productFits
  ram_source_arena_step
  decide

example : square.TimeSpaceOParsed slot (fun _ => True) (fun _ => 1) (fun _ => 1) := by
  fail_if_success program_footprint measured using allowed
  program_footprint unrestricted

example (body : p.BodyBound 0 0 (fun _ => 8)) :
    p.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) := by
  program_resources body

example (body : p.BodyBound 0 0 (fun n => a * n + b)) :
    p.TimeSpaceOParsed some (fun _ => True) id id := by
  program_resources body =>
    intro raw input parsed _
    simp only [Option.some.inj parsed, cursor]

example (body : p.FootprintBound 0 0 (fun n => a * n + b) (fun _ => 1)) :
    p.TimeSpaceOParsed some (fun _ => True) id (fun _ => 1) := by
  program_footprint body =>
    intro raw input parsed _
    cases Option.some.inj parsed

end ComplexityDocs.Verification.Eligibility
