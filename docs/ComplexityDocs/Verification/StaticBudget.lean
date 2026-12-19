/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import ComplexityDocs.Verification.RangeTactic
import Examples.Language.QuotientWindow
import Examples.Language.MixedTable

/-!
# Let code literals determine a sufficient width

A six-bit word fits 60. A five-bit word does not. The quotient example
uses 60 inside a helper and 24 in its caller. For a physical launch,
`ram_source_ranges_at` checks the actual width, including the helper.
For an asymptotic statement, `ram_source_some_width` infers one sufficient
width and checks the cover at that width. Monotonicity then transfers
the same cover to every larger machine.
-/

namespace ComplexityDocs.Verification.StaticBudget

open Complexity.Language Ram.LanguageCompiler
open Complexity.Language.Examples.QuotientWindow

example : RangeClosedAt 6 Ops.program Ops.hourId := by
  fail_if_success
    have : RangeClosedAt 5 Ops.program Ops.hourId := by ram_source_ranges_at
  ram_source_ranges_at

example : ∃ bits, RangeClosedAt bits Ops.program Ops.hourId := by
  ram_source_some_width

example {w : Nat} (large : 6 ≤ w) : RangeClosedAt w Ops.program Ops.hourId :=
  (show RangeClosedAt 6 Ops.program Ops.hourId by ram_source_ranges_at).mono large

/-!
Natural subtraction truncates at zero. The quotient and the remainder
never exceed the dividend, including with divisor zero under Lean's
natural-number semantics. Both operands must still fit. The shortcut
does not assume that sums or products preserve arbitrary word ranges.
-/

example : PrimBounded 3 (Γ := []) (.div (.nat 7) (.nat 0)) := by
  simp [PrimBounded, AtomBounded]

example : PrimBounded 3 (Γ := []) (.mod (.nat 7) (.nat 0)) := by
  simp [PrimBounded, AtomBounded]

example : ¬ PrimBounded 3 (Γ := []) (.sub (.nat 0) (.nat 8)) := by
  simp [PrimBounded, AtomBounded]

example : ¬ PrimBounded 3 (Γ := []) (.mul (.nat 4) (.nat 2)) := id

/-!
## One width policy for all inputs

`literalOverhead` accounts for the three bits already guaranteed by the
registered input policy. Its multiplier is fixed for the program.
`of_staticBudget` tries a one-word reservation or the stated space scale
plus one. For other layouts supply `storage` as an affine upper bound.
The independent correctness theorem supplies all successful accesses
and termination. Neither proof reruns the program to estimate a price.
-/

example : Complexity.Program.literalOverhead 3 = 0 := by decide
example : Complexity.Program.literalOverhead 6 = 1 := by decide

example : hourProgram.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) :=
  Complexity.Program.TimeSpaceOParsed.of_staticBudget hourProgram_correct hourBudget

open Complexity.Language.Examples.MixedTable in
example : queryProgram.TimeSpaceOParsed some legal (fun _ => 1) (fun x => x.1.size) :=
  Complexity.Program.TimeSpaceOParsed.of_staticBudget queryProgram_correct queryBudget

/-!
## Boundaries

The array update in the full-table guide passes 3 to a helper.
The index and write still need the independent source proof. An
increment could overflow on a fitting argument at any
width. Use a separate arithmetic realization for that case.
-/

open ComplexityDocs.Verification.RangeTactic

example : ∃ bits, RangeClosedAt bits Clip.program Clip.updateId := by
  fail_if_success
    have : ∃ bits, RangeClosedAt bits Increment.program Increment.nextId := by
      ram_source_some_width
  ram_source_some_width

end ComplexityDocs.Verification.StaticBudget
