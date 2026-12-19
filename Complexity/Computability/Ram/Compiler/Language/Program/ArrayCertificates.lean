/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.CostArithmetic
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayRead
import Complexity.Computability.Ram.Compiler.Language.Buffer.Replicate.Ready

/-!
# Opt-in certificates for array calls

`open scoped Complexity.Program.ArrayCertificates` enables lookup and
initialization certificates for source wrappers. The initial-input rule
only applies on its own heap and cursor. A subsequent read on a changed
heap needs a contents observation of that heap. Allocation must still fit.
-/

namespace Complexity.Program.ArrayCertificates

open Ram.LanguageCompiler

/-- Given `h : Program.width overhead xs ≤ w` for a preloaded `Array Nat`,
`program_array_input h [i, j]` supplies the initial argument ranges and
the word and reservation bounds for `xs.getD i 0` and `xs.getD j 0`.
The reservations have the *same* starting cursor. They do not combine
into a guarantee for two consecutive allocations. -/
macro "program_array_input " admitted:term:max " [" indices:term,* "]" : tactic => do
  let mut facts ← `(tactic| (
    have positive := Ram.LanguageCompiler.ArrayFunction.width_pos
      (Complexity.Program.width_base $admitted)
    have sourceFits : Ram.LanguageCompiler.EnvFits _ _ := Complexity.Program.RamInput.fits _ _
      (Complexity.Program.width_base $admitted)))
  for index in indices.getElems do
    facts ← `(tactic| (
      $facts:tactic
      have wordFits := Complexity.Program.RamInput.array_getD_zero_fits _ $admitted $index
      have room := Complexity.Program.RamInput.array_reserve_getD _ $admitted $index))
  return facts

/- These are equations for compiler-derived budgets, checked again if the
instruction selection changes. They never replace execution certificates. -/

@[program_cost_simps] theorem getNat_steps :
    Buffer.GetD.getNatBodyCost.val = 18 := rfl

@[program_cost_simps] theorem getBool_steps :
    Buffer.GetD.getBoolBodyCost.val = 18 := rfl

@[program_cost_simps] theorem replicateNat_steps (length : Nat) :
    (Buffer.Replicate.replicateNatBodyCost length).val = 14 * length + 24 := by
  rw [Buffer.Replicate.replicateNatBodyCost_linear]
  rfl

@[program_cost_simps] theorem replicateBool_steps (length : Nat) :
    (Buffer.Replicate.replicateBoolBodyCost length).val = 14 * length + 24 := by
  rw [Buffer.Replicate.replicateBoolBodyCost_linear]
  rfl

attribute [scoped program_cost]
  Buffer.GetD.getNat_arenaCostBound
  Buffer.GetD.getBool_arenaCostBound
  Buffer.Replicate.replicateNat_arenaCostBound
  Buffer.Replicate.replicateBool_arenaCostBound

attribute [scoped program_measured]
  Buffer.GetD.getNat_arenaMeasured
  Buffer.GetD.getBool_arenaMeasured
  RamInput.array_getD_measured
  Buffer.Replicate.replicateNat_arenaMeasured
  Buffer.Replicate.replicateBool_arenaMeasured

end Complexity.Program.ArrayCertificates
