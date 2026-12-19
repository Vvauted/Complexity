/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.Program.ScalarFootprint

/-!
# Measuring a scalar program with one heap word

[Loop budgets](ComplexityDocs/Verification/LoopBudgets.html) ·
[Space](ComplexityDocs/Verification/Space.html)

The input `n` arrives in the call frame. The heap needs just address zero for
the allocator cursor. Apply `Program.FootprintBound.of_nat` to start the body
with cursor and heap limit both equal to one. The proof receives the width
policy and the fact that `n` fits. Multiplication also needs the product to fit.
-/

namespace ComplexityDocs.Verification.ScalarFootprint

open Complexity

source_program Square where
  def run (n : Nat) : Nat := do
    return n * n

def square : Complexity.Program Nat Nat := program% Square.run

private theorem measured : square.FootprintBound 0 1 (fun _ => 8) (fun _ => 1) := by
  apply Program.FootprintBound.of_nat
  intro n w admitted fits
  have productFits := Program.nat_sq_lt_word admitted
  rw [pow_two] at productFits
  ram_source_arena_step
  decide

/-!
The eight steps cover the body. When publishing the bound, `program_footprint`
also charges the invocation and the entry frame.
-/

example : square.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) := by
  program_footprint measured

/-!
## How much width is enough?

Overhead `k` multiplies the base width by `k + 1`. This gives room for
`n ^ (k + 1)`, including at the minimum width for zero and one.
-/

example {n w : Nat} (admitted : Program.width 2 n ≤ w) : n ^ 3 < 2 ^ w :=
  Program.nat_pow_lt_word admitted

example : (0 : Nat) ^ 1 < 2 ^ 3 := Program.nat_pow_lt_word (k := 0) (n := 0) (by decide)
example : (0 : Nat) ^ 2 < 2 ^ 6 := Program.nat_sq_lt_word (n := 0) (by decide)
example : (1 : Nat) ^ 2 < 2 ^ 8 := Program.nat_sq_lt_word (n := 1) (by decide)

-- At the base width for four, the square is exactly the first unrepresentable value.
example : Program.width 0 (4 : Nat) = 4 ∧ 4 < 2 ^ 4 ∧ ¬ 4 ^ 2 < 2 ^ 4 ∧
    ¬ Program.width 1 (4 : Nat) ≤ 4 := by decide

end ComplexityDocs.Verification.ScalarFootprint
