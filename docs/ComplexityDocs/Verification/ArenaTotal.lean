/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchTotal
import Complexity.Language.Buffer.Replicate

/-!
# Reusing source totality in an arena launch

[Invocation contracts](ComplexityDocs/Verification/FunctionContract.html) ·
[Connecting source proofs to RAM](ComplexityDocs/Verification/Compilation.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.LaunchTotal`.
Use `launch.execute_total total input ready` when the final cursor is known.
Lean can infer it from the goal or you can supply `(finalCursor := ...)`.
The callback `ready` receives the successful source execution and its
postcondition on the returned value and final heap. It proves `ArenaReady`
for that execution, including space for any temporary allocations.
The result retains the actual halted invocation and instruction count.
An upper bound on the count needs a separate cost proof.

## Allocating a fresh array

`replicateNat_refines` supplies the source contract. The two equalities
identify the represented inputs. The launch supplies their word ranges.
Use `@launch.arguments` to keep the implicit field type of `EnvFits` general
while simplifying the argument list in parameter order.
-/

namespace ComplexityDocs.Verification.ArenaTotal

open Complexity.Language Ram.LanguageCompiler
open Complexity.Language.Buffer.Replicate

variable {w heapLimit cursor length initial : Nat} {heap : Heap}

example {placement : Nat → Ram.Word w} {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch program replicateNatId 0 heapLimit placement
      (replicateNat_args length initial) heap cursor entry)
    (space : cursor + length ≤ heapLimit) :
    ∃ run : FunctionArenaExecution program replicateNatId 0 heapLimit placement
        (replicateNat_args length initial) heap entry,
      run.value.Contents run.heap (Array.replicate length initial) ∧
      run.cursor = cursor + length := by
  have total := replicateNat_refines (length, initial) trivial
  fail_if_success exact launch.execute_total total ⟨rfl, rfl⟩
  refine launch.execute_total total ⟨rfl, rfl⟩ ?_
  intro finish value execution _
  have fits := @launch.arguments
  simp only [replicateNat_args, EnvFits.cons_nat_iff] at fits
  obtain ⟨lengthFits, initialFits, _⟩ := fits
  cases execution with
  | alloc body =>
    cases body
    exact .alloc initialFits space (.ret _ _ lengthFits)

/-!
The allocation reserves exactly `length` words and the return keeps them.
Even at length zero the source allocates a fresh object, although the cursor
stays put. Insufficient capacity or any other final cursor rules out readiness.
-/

example {finish value} {finalCursor : Nat}
    (execution : Exec program (program.body replicateNatId)
      ⟨replicateNat_args length initial, heap⟩ finish (.returned value))
    (invalid : heapLimit < cursor + length ∨ finalCursor ≠ cursor + length) :
    ¬ ArenaReady execution w heapLimit 0 cursor finalCursor := by
  intro ready
  cases ready with
  | alloc _ capacity returned =>
    cases returned
    exact invalid.elim (Nat.not_lt_of_le capacity) (fun wrong => wrong rfl)

end ComplexityDocs.Verification.ArenaTotal
