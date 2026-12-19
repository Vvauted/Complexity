/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.BufferAccess
import Complexity.Computability.Ram.Compiler.Language.Tactic

/-!
# Proving buffer access during realization

[Compilation](ComplexityDocs/Verification/Compilation.html) ·
[Heap frames](ComplexityDocs/Verification/FrameAutomation.html)

Import `Complexity.Computability.Ram.Compiler.Language.BufferAccess`. Use
`buffer_access` on the existential natural-number read and scalar write goals
left by `ram_source_realize` or `ram_source_realize_step`. Expose the contents
and range hypotheses first. If you already have a successful read equation,
`buffer_access using loaded` selects it explicitly, even across a call that
proves the heap unchanged.

## Copy a neighboring cell

The helper reads the successor and writes its value one cell to the left.
Its precondition bounds the successor index and the one value being read.
The write needs a different index proof, which follows by arithmetic.
`observed.size_eq` relates the array size to the descriptor length so that
`omega` can also discharge the separate word ranges of both indices.
-/

namespace ComplexityDocs.Verification.BufferAccess

open Complexity.Language Ram.LanguageCompiler

source_program Neighbors where
  def pull (xs : Buffer Nat) (i : Nat) : Nat := do
    let next ← xs.get (i + 1)
    xs.set i next
    return next

example (values : Array Nat) (w : Nat) :
    FunctionRealizable Neighbors.program w 0 Neighbors.pullId
      (fun args heap => args.head.Contents heap values ∧ args.head.length < 2 ^ w ∧
        ∃ h : args.tail.head + 1 < values.size, values[args.tail.head + 1]'h < 2 ^ w) := by
  ram_source_realize (xs i)
  all_goals
    rcases ‹xs.Contents _ values ∧ _ ∧ _› with ⟨observed, lengthFits, inside, fits⟩
    have := observed.size_eq
    first | buffer_access | omega

/-!
For a read followed by a write at the same index, select the same observation
for both access goals. The new value's range remains explicit.
-/

source_program Exchange where
  def replace (xs : Buffer Nat) (i : Nat) (v : Nat) : Nat := do
    let old ← xs.get i
    xs.set i v
    return old

example (a : Array Nat) (w : Nat) :
    FunctionRealizable Exchange.program w 0 Exchange.replaceId
      (fun args heap => args.head.Contents heap a ∧ args.head.length < 2 ^ w ∧
        args.tail.tail.head < 2 ^ w ∧ ∃ hi : args.tail.head < a.size,
          a[args.tail.head]'hi < 2 ^ w) := by
  ram_source_realize (xs i v)
  all_goals
    rcases ‹xs.Contents _ a ∧ _ ∧ _› with ⟨obs, len, vfit, hi, fit⟩
    have sz := obs.size_eq
    have loaded := obs.read hi
    first | buffer_access using loaded | omega

/-!
## Which facts suffice?

An upper bound can justify the read range. A successful read already
establishes access for a write to the same cell in that heap. The realization
rule checks the stored value's word range separately.
-/

example {xs : Buffer .nat} {heap : Heap} {values : Array Nat} {i w : Nat}
    (observed : xs.Contents heap values) (inside : i < values.size)
    (room : values[i] + 1 < 2 ^ w) :
    ∃ v, heap.read xs i = .ok v ∧ v < 2 ^ w := by
  buffer_access

example {xs : Buffer .nat} {heap : Heap} {i old value w : Nat}
    (loaded : heap.read xs i = .ok old) (room : old + 1 < 2 ^ w) :
    (∃ v, heap.read xs i = .ok v ∧ v < 2 ^ w) ∧
      (∃ finish, heap.write xs i value = .ok finish) := by
  constructor <;> buffer_access

/-!
## Reuse a read after a call

Suppose a helper returned `next` and established `post`. Its heap equality
lets the caller reuse `loaded` at the returned heap. The read still needs
a word bound for `old`, here implied by the bound on the increment. Run the
tactic before simplifying the read equation out of the goal.
-/

example {xs : Buffer .nat} {before current : Heap} {i old next w : Nat}
    (loaded : before.read xs i = .ok old) (post : next = old + 1 ∧ current = before)
    (room : old + 1 < 2 ^ w) :
    (∃ v, current.read xs i = .ok v ∧ v < 2 ^ w) ∧
      (∃ finish, current.write xs i next = .ok finish) := by
  constructor <;> buffer_access using loaded

/-!
A direct equality also suffices. Write access works for either scalar type.
-/

example {kind : CellTy} {xs : Buffer kind} {before current : Heap}
    {i : Nat} {old next : CellValue kind} (loaded : before.read xs i = .ok old)
    (same : current = before) : ∃ finish, current.write xs i next = .ok finish := by
  buffer_access using loaded

/-!
## Check the boundary

An explicit selection must match the requested cell even when another read
would work. A different heap needs a fresh observation or a justified frame.
An index equal to the array size is outside the view. Without a range, a
valid read alone cannot establish representability.
-/

example {xs : Buffer .nat} {heap : Heap} {i old next : Nat}
    (loaded : heap.read xs i = .ok old) (neighbor : heap.read xs (i + 1) = .ok next) :
    (∃ h, heap.write xs i next = .ok h) ∧ (∃ h, heap.write xs (i + 1) old = .ok h) := by
  constructor
  · buffer_access using loaded
  · fail_if_success buffer_access using loaded
    buffer_access using neighbor

example {xs : Buffer .nat} {before current : Heap} {i old next w : Nat}
    (loaded : before.read xs i = .ok old) :
    (next = old + 1 ∧ current = before) → old < 2 ^ w →
      ∃ v, current.read xs i = .ok v ∧ v < 2 ^ w := by
  fail_if_success
    have : ∃ h, current.write xs i next = .ok h := by buffer_access using loaded
  intro post
  fail_if_success
    have : ∃ v, current.read xs i = .ok v ∧ v < 2 ^ w := by buffer_access using loaded
  intro fits
  buffer_access using loaded

example {xs : Buffer .nat} {before current : Heap} {values : Array Nat} {i w : Nat}
    (observed : xs.Contents before values) (inside : i < values.size)
    (fits : values[i] < 2 ^ w) :
    xs.Contents current values → ∃ v, current.read xs i = .ok v ∧ v < 2 ^ w := by
  have loaded := observed.read inside
  fail_if_success have : ∃ v, current.read xs i = .ok v ∧ v < 2 ^ w := by buffer_access
  fail_if_success have : ∃ h, current.write xs i 0 = .ok h := by buffer_access
  fail_if_success have : ∃ h, before.write xs (i + 1) 0 = .ok h := by buffer_access
  fail_if_success have : ∃ h, before.write xs values.size 0 = .ok h := by buffer_access
  intro refreshed
  buffer_access

example {xs : Buffer .nat} {heap : Heap} {values : Array Nat} {i old w : Nat}
    (observed : xs.Contents heap values) (inside : i < values.size)
    (loaded : heap.read xs i = .ok old) :
    values[i] < 2 ^ w → (∃ v, heap.read xs i = .ok v ∧ v < 2 ^ w) ∧
      (∃ h, heap.write xs i 0 = .ok h) := by
  fail_if_success have : ∃ v, heap.read xs i = .ok v ∧ v < 2 ^ w := by buffer_access
  intro fits
  constructor <;> buffer_access

end ComplexityDocs.Verification.BufferAccess
