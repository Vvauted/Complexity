/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic

/-!
# Skipping a call for an empty slot

A zero in the next slot means there is no payload to decode.
-/

namespace ReadGuards

open Complexity.Language Ram.LanguageCompiler

source_program Slots where
  def decode (code : Nat) : Nat := do
    return code - 1

  def lookup (xs : Buffer Nat) (i : Nat) : Nat := do
    let code ← xs.get (i + 1)
    if code = 0 then
      return 0
    else
      let value ← decode code
      return value

open Slots

/-- The payload follows its header. -/
def nextSlot (i : Nat) : Nat := i.succ

/-- A missing payload returns zero and leaves the heap intact. -/
theorem lookup_empty (xs : Buffer .nat) (i : Nat) (heap : Heap)
    (read : heap.read xs (nextSlot i) = .ok 0) :
    lookup xs i heap = Part.some (.ok 0, heap) := by
  rw [lookup_eq]
  change heap.read xs (i + 1) = .ok 0 at read
  simp [source_eval, read]

/-- The empty slot skips the decoder, so no internal call is charged. -/
theorem lookup_empty_bounds :
    FunctionWorkDepth program lookupId
      (lookup_onArgs fun xs i heap => heap.read xs (nextSlot i) = .ok 0)
      (fun _ _ => 20 + 2) (fun _ _ => 0) := by
  ram_source_bounds_intro (xs i)
  intro heap read
  change heap.read xs (nextSlot i) = .ok 0 at read
  fail_if_success (clear read; solve | ram_source_bounds)
  ram_source_bounds

end ReadGuards

namespace ReadGuards

open Complexity.Language Ram.LanguageCompiler

/-! ## Rejecting a request above a threshold -/

source_program Requests where
  def approve (amount : Nat) : Nat := do
    return amount + 1

  def submit (xs : Buffer Nat) (i : Nat) (limit : Nat) : Nat := do
    let amount ← xs.get i
    if amount < limit then
      let receipt ← approve amount
      return receipt
    else
      return 0

open Requests

/-- An over-limit request returns zero and leaves the heap intact. -/
theorem submit_rejected (xs : Buffer .nat) (i limit n : Nat) (heap : Heap)
    (read : heap.read xs i = .ok n) (over : limit < n) :
    submit xs i limit heap = Part.some (.ok 0, heap) := by
  rw [submit_eq]
  simp [source_eval, read, Nat.not_lt_of_ge over.le]

/-- The reverse comparison rules out approval without a bound for the helper. -/
theorem submit_rejected_bounds (n : Nat) :
    FunctionWorkDepth program submitId
      (submit_onArgs fun xs i limit heap => heap.read xs i = .ok n ∧ limit < n)
      (fun _ _ => 20 + 2) (fun _ _ => 0) := by
  ram_source_bounds_intro (xs i limit)
  rintro heap ⟨read, over⟩
  fail_if_success (clear over; solve | ram_source_bounds)
  fail_if_success (clear read; solve | ram_source_bounds)
  fail_if_success (generalize i = j; solve | ram_source_bounds)
  fail_if_success (generalize xs = other; solve | ram_source_bounds)
  fail_if_success (generalize heap = old; solve | ram_source_bounds)
  ram_source_bounds

end ReadGuards
