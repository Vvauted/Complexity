/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Realization.ReachableTactic
import Complexity.Language.Syntax

/-!
# Checking word ranges across a function table

Import `Complexity.Computability.Ram.Compiler.Language.Realization.RangeTactic`.
Use `ram_source_ranges` on the whole `∀ fn` premise of
`FunctionRealizable.of_rangePreserving_depth`, before introducing `fn`.

Here the helper returns one of its arguments. The caller caps a cell at three
and reports whether it wrote the cell. Its literal call argument and both
Boolean results must fit.
-/

namespace ComplexityDocs.Verification.RangeTactic

open Complexity.Language Ram.LanguageCompiler

source_program Clip where
  def cap (x : Nat) (limit : Nat) : Nat := do
    if x < limit then
      return x
    else
      return limit

  def update (xs : Buffer Nat) (i : Nat) : Bool := do
    let old ← xs.get i
    let value ← cap old 3
    if value < old then
      xs.set i value
      return true
    return false

example (w : Nat) (hw : 0 < w) (fits : 3 < 2 ^ w) :
    ∀ fn, RangePreserving w (Clip.program.body fn) := by
  ram_source_ranges

/-!
The tactic checks the actual body at each finite index. A call checks its
arguments and continuation. Even a recursive callee is checked once at its
own index. Zero and `false` fit at every width. For one and `true`, the
hypothesis `0 < w` from realization suffices. For larger literals, supply
their bounds or use a concrete width. A [static budget](ComplexityDocs/Verification/StaticBudget.html)
can infer a sufficient width for an asymptotic proof.
-/

example : ∀ fn, RangePreserving 2 (Clip.program.body fn) := by
  fail_if_success
    have : ∀ w, 0 < w → ∀ fn, RangePreserving w (Clip.program.body fn) := by
      intro w hw
      ram_source_ranges
  fail_if_success
    have : ∀ fn, RangePreserving 1 (Clip.program.body fn) := by ram_source_ranges
  ram_source_ranges

/-!
## Reading a rejection

The diagnostic gives a zero-based slot and any missing literal bound.
Natural subtraction, division and remainder require both operands to fit.
Addition and multiplication require separate bounds on their results. A loop
in slot 1 also prevents a whole-table proof, even if slot 0 never calls it.
Use the general realization rules for such bodies.
-/

source_program Increment where
  def next (x : Nat) : Nat := do
    return x + 1

source_program Mixed where
  def copy (x : Nat) : Nat := do
    return x

  def raiseTo (x : Nat) (limit : Nat) : Nat := do
    let mut y := x
    while y < limit do
      y := limit
    return y

example : RangePreserving 8 (Mixed.program.body Mixed.copyId) := by
  fail_if_success
    have : ∀ fn, RangePreserving 8 (Increment.program.body fn) := by ram_source_ranges
  fail_if_success
    have : ∀ fn, RangePreserving 8 (Mixed.program.body fn) := by ram_source_ranges
  exact True.intro

/-- Check just the call-closed portion that starts at the copy. -/
example : RangeClosedAt 8 Mixed.program Mixed.copyId := by
  fail_if_success
    have : RangeClosedAt 8 Mixed.program Mixed.raiseToId := by ram_source_ranges_at
  ram_source_ranges_at

/-!
See [call coverage](ComplexityDocs/Verification/CallCoverage.html)
for the closed-set condition, including cyclic and conditional calls.

The range proof alone gives no valid index for `xs.get i`. The successful
source execution supplies access safety and termination. Realization also
requires positive width, fitting inputs and heap cells, and sufficient call
depth. The instruction bound remains a separate proof.
-/

end ComplexityDocs.Verification.RangeTactic
