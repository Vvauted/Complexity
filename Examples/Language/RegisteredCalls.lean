/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Program.Syntax
import Complexity.Computability.Ram.Compiler.Language.Program.WrapperTactic
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayRead

/-!
# Registered defaulted reads in a generated wrapper

The first result selects the second index. The second read needs the original
heap and cursor, so both observations from the first call matter.
-/

namespace Complexity.Examples.RegisteredCalls

open Language Program Ram.LanguageCompiler

source_program Lookup where
  def follow (xs : Array Nat) : Nat := do
    let index := xs.getD 0 0
    return xs.getD index 0

def follow : Complexity.Program (Array Nat) Nat := program% Lookup.follow

attribute [local program_cost] Buffer.GetD.getBool_arenaCostBound

/-- The correct function, but no call satisfies its precondition. -/
@[local program_cost] private theorem unavailable (w limit depth : Nat) :
    FunctionArenaCostBound Language.Buffer.GetD.program
      (Language.Buffer.GetD.program.body Language.Buffer.GetD.getNatId)
      id (fun _ _ => False) w limit depth (fun _ => 0) := by
  intro _ _ impossible
  contradiction

/-- A product with a proof-independent extra field is a valid index, but it
cannot be reconstructed as the argument environment or its tuple of values. -/
@[local program_cost] private theorem extraIndex (w limit depth : Nat) :
    FunctionArenaCostBound Language.Buffer.GetD.program
      (Language.Buffer.GetD.program.body Language.Buffer.GetD.getNatId)
      (fun x : Env [.buffer .nat, .nat, .nat] × Unit => x.1)
      (fun _ _ => True) w limit depth (fun _ => Buffer.GetD.getNatBodyCost.val + 3) := by
  intro x heap ok finish value execution cursor finalCursor ready steps cost
  exact Nat.le_succ_of_le (Buffer.GetD.getNat_arenaCostBound w limit depth
    x.1 heap ok finish value execution ready cost)

/-- A single budget chosen before the input, width and heap limit. -/
def uniform : { bound : Nat // ∀ (xs : Array Nat) (w limit : Nat),
    StmtArenaCostBound follow.source w limit 1 (follow.source.body follow.fn)
      ⟨follow.args xs, Input.heap xs⟩ bound } := ⟨_, by
  intro xs w limit
  fail_if_success (program_wrapper_cost <;> done)
  fail_if_success
    (program_wrapper_cost [extraIndex w limit 0 at
      (Language.Buffer.GetD.getNat_args (Input.args xs).head 1 0, ())] <;> done)
  program_wrapper_cost [Buffer.GetD.getNat_arenaCostBound w limit 0]⟩

attribute [local program_cost] Buffer.GetD.getNat_arenaCostBound
attribute [local program_measured] RamInput.array_getD_measured

/-- The automatic pass recovers the same uniform budget as the explicit proof. -/
theorem cost (xs : Array Nat) (w limit : Nat) :
    StmtArenaCostBound follow.source w limit 1 (follow.source.body follow.fn)
      ⟨follow.args xs, Input.heap xs⟩ uniform.val := by
  dsimp only [uniform]
  -- The valid hint wins at the first call. Its extra step exceeds this budget.
  fail_if_success
    (program_wrapper_cost [extraIndex w limit 0 at
      (Language.Buffer.GetD.getNat_args (Input.args xs).head 0 0, ())]
     done)
  program_wrapper_cost

-- A wrong explicit index must not commit its larger bound at either call.
example (xs : Array Nat) (w limit : Nat) :
    StmtArenaCostBound follow.source w limit 1 (follow.source.body follow.fn)
      ⟨follow.args xs, Input.heap xs⟩ uniform.val := by
  dsimp only [uniform]
  program_wrapper_cost [extraIndex w limit 0 at
    (Language.Buffer.GetD.getNat_args (Input.args xs).head 1 0, ())]

/-- The observed first value is the actual index for the next read. -/
theorem measured (xs : Array Nat) (w limit : Nat) (h : Program.width 0 xs ≤ w) :
    ArenaMeasured follow.source w limit 1 (follow.source.body follow.fn)
      (fun _ control _ steps => ∃ value, control = .returned value ∧
        value = xs.getD (xs.getD 0 0) 0 ∧ steps ≤ 1000)
      ⟨follow.args xs, Input.heap xs⟩ (RamInput.cursor xs) := by
  have sourceFits : EnvFits w (Input.args xs) := RamInput.fits xs w (Program.width_base h)
  have readSteps : Buffer.GetD.getNatBodyCost.val ≤ 100 := by decide
  have indexFits := RamInput.array_getD_zero_fits xs h 0
  fail_if_success
    (clear h
     program_wrapper_measured
     all_goals try dsimp only at *
     all_goals try program_wrapper_steps
     all_goals omega)
  program_wrapper_measured
  all_goals dsimp only at *
  all_goals program_wrapper_steps
  all_goals omega

end Complexity.Examples.RegisteredCalls
