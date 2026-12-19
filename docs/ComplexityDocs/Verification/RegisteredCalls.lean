/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Program.Syntax
import Complexity.Computability.Ram.Compiler.Language.Program.WrapperTactic
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayRead
import Complexity.Computability.Ram.Compiler.Language.Buffer.Replicate.Ready

/-!
# Registering operation certificates for wrapper calls

[Verification](ComplexityDocs/Verification.html) · [Manual](ComplexityDocs.html)

Import `Complexity.Computability.Ram.Compiler.Language.Program.WrapperTactic`
for the tactics and attributes. Import the operation theorems separately.
In this example the first word determines how many zeroes to allocate. The
read can return its fallback, including on an empty input.
-/

namespace ComplexityDocs.RegisteredCalls

open Complexity Complexity.Language Complexity.Program Ram.LanguageCompiler

source_program Zeros where
  def make (xs : Array Nat) : Array Nat := do
    let count := xs.getD 0 0
    return Array.replicate count 0

def zeros : Complexity.Program (Array Nat) (Array Nat) := program% Zeros.make

/-!
## Reuse the declarations at every call

`attribute [local program_cost]` selects existing
`FunctionArenaCostBound` theorems in this scope. Register an `ArenaMeasured`
theorem with `[local program_measured]`. You can also put the corresponding
attribute on a theorem when declaring it. Lean's `scoped` and global attribute
forms work too. Use local registrations to keep the choice specific to a proof
section.
-/

attribute [local program_cost] Buffer.GetD.getNat_arenaCostBound
  Buffer.Replicate.replicateNat_arenaCostBound
attribute [local program_measured] RamInput.array_getD_measured
  Buffer.Replicate.replicateNat_arenaMeasured

/-- The read supplies the actual allocation length. The measured continuation
retains both counts, including the initialization of each callee exactly once. -/
example (xs : Array Nat) (w : Nat) (admitted : Program.width 0 xs ≤ w) :
    ArenaMeasured zeros.source w (ArrayFunction.heapLimit w) 1
      (zeros.source.body zeros.fn)
      (fun _ control _ steps => ∃ value, control = .returned value ∧
        steps ≤ 14 * xs.getD 0 0 + 1000)
      ⟨zeros.args xs, Input.heap xs⟩ (RamInput.cursor xs) := by
  have sourceFits : EnvFits w (Input.args xs) :=
    RamInput.fits xs w (Program.width_base admitted)
  have countFits := RamInput.array_getD_zero_fits xs admitted 0
  have capacity := RamInput.array_reserve_getD xs admitted 0
  have readSteps : Buffer.GetD.getNatBodyCost.val ≤ 100 := by decide
  have fillSteps : (Buffer.Replicate.replicateNatBodyCost (xs.getD 0 0)).val ≤
      14 * xs.getD 0 0 + 100 := by
    rw [Buffer.Replicate.replicateNatBodyCost_linear]
    exact Nat.add_le_add_left (by decide) _
  program_wrapper_measured
  all_goals dsimp only at *
  all_goals program_wrapper_steps
  all_goals omega

/-!
## What the search checks

* At each call, bracketed terms are tried left to right, followed by the
  active declarations in registration order. Both bare tactics also accept
  `[]`. The first locally applicable proof wins. A failed attempt restores
  tactic state. There is no search for the cheapest budget or backtracking
  after a later call or arithmetic comparison fails.
* A theorem must conclude the corresponding contract on a direct
  `p.body fn` projection. The wrapper checks the actual function under the
  identity, `Program.extend` or `Program.link` embedding, the width, heap limit
  and remaining depth. A measured proof also has to match the entry locals,
  heap and cursor. Its postcondition must have the returned-value form
  `∃ v, control = .returned v ∧ P finish v cursor steps`.
* The theorem's parameters are instantiated by matching and by discharging
  its premises from local assumptions or simple facts. Supply range, contents
  and capacity facts explicitly. A previous call can provide a heap or cursor
  equality only if its contract proves one.
* `program_wrapper_cost` reconstructs an index from the actual environment or
  its right-associated value tuple. It checks the argument equation and the
  precondition at this heap. Use `program_wrapper_cost [proof at index]` for
  other indices. No mathematical contents are decoded from a handle.
* For a registered measurement the tactic also tries a registered cost theorem
  for that body using `ArenaMeasured.with_call_bound`. This adds an inequality
  about the very same execution. Without such a theorem the measurement can
  still apply. Explicit measured hints keep their own postcondition.
* If no candidate fits, structural proof continues through the callee body.
  Unsupported operations, missing range facts and final comparisons may leave
  goals. A cost implication alone establishes neither readiness nor termination.

The [chained reads example](##Examples.Language.RegisteredCalls) checks the
separate uniform cost pass and failed matches.
-/

end ComplexityDocs.RegisteredCalls
