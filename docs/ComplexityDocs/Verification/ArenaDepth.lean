/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Depth
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Language.Syntax

/-!
# Reusing a measurement at a larger call depth

[Measured returns](ComplexityDocs/Verification/ArenaReturns.html) ·
[Arena launches](ComplexityDocs/Verification/ArenaTotal.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Depth`.
Use `measured.mono_depth le` with a proof that the available depth covers
the original one. For sequential calls with different requirements, use
`Nat.le_max_left` and `Nat.le_max_right` to give both the same allowance.
The first call releases its stack frame before the second starts. Any
retained allocation still occupies the arena.

## A caller that keeps a fresh buffer

The leaf needs zero nested calls. Its caller needs one. The allocation
changes the heap even when the requested length is zero.
-/

namespace ComplexityDocs.Verification.ArenaDepth

open Complexity.Language Ram.LanguageCompiler

source_program Reserve where
  def zeros (n : Nat) : Buffer Nat := do
    let xs ← Buffer.alloc n 0
    return xs

  def relay (n : Nat) : Buffer Nat := do
    let xs ← zeros n
    return xs

open Reserve

variable {w limit cursor n : Nat} {heap : Heap}

/-- The allocator initializes each word and the return copies the buffer fields. -/
def zerosSteps (n : Nat) := 14 * n + 18 + (2 * fieldCount (.buffer .nat) + 2)

/-- Keep the exact allocation, cursor and count together at depth zero. -/
theorem zeros_measured (fits : n < 2 ^ w) (space : cursor + n ≤ limit) :
    ArenaMeasured program w limit 0 (program.body zerosId)
      (fun finish ctrl last steps => ∃ xs, ctrl = .returned xs ∧
        xs = (heap.alloc (τ := .nat) n 0).1 ∧ finish.heap = (heap.alloc (τ := .nat) n 0).2 ∧
        last = cursor + n ∧ steps = zerosSteps n)
      ⟨zeros_args n, heap⟩ cursor := by
  refine ArenaMeasured.alloc (Nat.two_pow_pos w) space ?_
  exact ArenaMeasured.ret fits ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The call includes the leaf's initialization. The caller also returns the buffer. -/
def relaySteps (n : Nat) :=
  callCost program zerosId (zerosSteps n + 2) + (2 * fieldCount (.buffer .nat) + 2)

/-- The caller passes all spare levels to the leaf, including the case of
zero spare levels. Its continuation uses the actual returned buffer and heap. -/
theorem relay_measured (spare : Nat) (fits : n < 2 ^ w) (space : cursor + n ≤ limit) :
    ArenaMeasured program w limit (spare + 1) (program.body relayId)
      (fun finish ctrl last steps =>
        ctrl = .returned (heap.alloc (τ := .nat) n 0).1 ∧
        finish.heap = (heap.alloc (τ := .nat) n 0).2 ∧ last = cursor + n ∧ steps = relaySteps n)
      ⟨relay_args n, heap⟩ cursor := by
  have leaf := (zeros_measured (heap := heap) fits space).mono_depth (Nat.zero_le spare)
  ram_source_arena_call measured using leaf as finish xs last steps observed range
  obtain ⟨rfl, sameHeap, rfl, rfl⟩ := observed
  exact ArenaMeasured.ret range ⟨rfl, sameHeap, rfl, rfl⟩

/-!
## Sharing a depth bound

`ArenaReturns.mono_depth` leaves the time bound and final cursor alone.
Use `ArenaMeasured.mono_depth` directly when later reasoning needs the
heap equality or exact count. At the individual execution level,
`ArenaReady.mono_depth` and `ArenaExecutionCost.mono_depth` keep the same
source execution. A RAM launch must still provide stack capacity at the
chosen depth.
-/

example (other : Nat) (fits : n < 2 ^ w) (space : cursor + n ≤ limit) :
    ArenaReturns program w limit (max 1 other) (program.body relayId)
      ⟨relay_args n, heap⟩ cursor (cursor + n) (relaySteps n) := by
  have one : ArenaReturns program w limit 1 (program.body relayId)
      ⟨relay_args n, heap⟩ cursor (cursor + n) (relaySteps n) := by
    refine (relay_measured (heap := heap) 0 fits space).mono_post ?_
    rintro _ _ _ _ ⟨rfl, _, rfl, rfl⟩
    exact ⟨_, rfl, rfl, le_rfl⟩
  exact one.mono_depth (Nat.le_max_left 1 other)

/-!
For an exact result, lift the original measurement before applying the
launch. The launch supplies the length's word range. The caller supplies
space for the new buffer. The body count includes two more instructions
for the caller's own initialization.
-/

example (other : Nat) {placement : Nat → Ram.Word w} {initial : Ram.Source.State w}
    (launch : FunctionArenaLaunch program relayId (max 1 other) limit placement
      (relay_args n) heap cursor initial) (space : cursor + n ≤ limit) :
    ∃ run : FunctionArenaExecution program relayId (max 1 other) limit placement
        (relay_args n) heap initial,
      run.value = (heap.alloc (τ := .nat) n 0).1 ∧ run.heap = (heap.alloc (τ := .nat) n 0).2 ∧
      run.cursor = cursor + n ∧ run.bodySteps = relaySteps n + 2 := by
  have fits : n < 2 ^ w := launch.arguments .here
  have one := relay_measured (heap := heap) 0 fits space
  obtain ⟨_, _, _, _, _, _, cost, rfl, sameHeap, rfl, rfl⟩ :=
    one.mono_depth (Nat.le_max_left 1 other)
  rw [← sameHeap]
  exact cost.execute launch

/-!
## Why zero fails for the caller

No time budget or final cursor makes a call ready at depth zero.
Even if the outer frame fits, the compiled invocation must execute the
nested call after its flag initialization. The second check rules out
a depth-zero execution of that actual lowered body.
-/

example (last bound : Nat) :
    ¬ ArenaReturns program w limit 0 (program.body relayId)
      ⟨relay_args n, heap⟩ cursor last bound := by
  rintro ⟨_, _, _, _, _, ready, _⟩
  cases ready

example {placement : Nat → Ram.Word w} {initial : Ram.Source.State w} :
    ¬ Nonempty (FunctionArenaExecution program relayId 0 limit placement
      (relay_args n) heap initial) := by
  rintro ⟨run⟩
  obtain ⟨_, _, _, body, _⟩ := run.invocation.erase
  cases body with
  | seq _ core =>
    cases core with
    | seq call _ => cases call

end ComplexityDocs.Verification.ArenaDepth
