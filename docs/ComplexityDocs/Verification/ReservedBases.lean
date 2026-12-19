/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedBases

/-!
# Reserving the bases of empty inputs

Use `ReservedBases.base raw w found` when a launch proof needs the starting
address of every preloaded object to lie at or before the initial cursor.
A bound on addresses of occupied cells alone gives no information about an
empty array. The base bound works at every width. A launch still requires
its own width and capacity proofs.
-/

namespace ComplexityDocs.Verification.ReservedBases

open Complexity.Program

example : ReservedBases (Bool × Nat × Nat) := inferInstance

example : ReservedBases (Array Nat × Array Nat × Nat × Nat × Nat) := inferInstance

example : ReservedBases (Unit × Array Bool × Nat × Array Nat × Bool × Array Bool) :=
  inferInstance

/-!
The tail is packed first. The two empty arrays have distinct object identifiers
but share the cursor as their base at width 8. Both lookups succeed.
-/

private def emptyPair : Array Nat × Array Nat × Nat × Nat × Nat := (#[], #[], 0, 0, 0)

example (w : Nat) :
    (RamInput.placement emptyPair w 0).toNat ≤ RamInput.cursor emptyPair :=
  ReservedBases.base emptyPair w (id := 0) (obj := .buffer .nat #[]) rfl

example (w : Nat) :
    (RamInput.placement emptyPair w 1).toNat ≤ RamInput.cursor emptyPair :=
  ReservedBases.base emptyPair w (id := 1) (obj := .buffer .nat #[]) rfl

example : (RamInput.placement emptyPair 8 0).toNat = RamInput.cursor emptyPair ∧
    (RamInput.placement emptyPair 8 1).toNat = RamInput.cursor emptyPair := by
  decide

example : ¬ (RamInput.placement emptyPair 8 1).toNat < RamInput.cursor emptyPair := by
  decide

/-!
For a custom tail, prefix stability lets the array layout be constructed.
It says nothing about the tail's physical bases. Supply that proof separately.
-/

example {β : Type} [Input β] [Input.PrefixClosed β] [RamInput β] :
    ReservedBases β → ReservedBases (Array Bool × β) := by
  fail_if_success have : ReservedBases (Array Bool × β) := inferInstance
  intro certified
  exact inferInstance

end ComplexityDocs.Verification.ReservedBases
