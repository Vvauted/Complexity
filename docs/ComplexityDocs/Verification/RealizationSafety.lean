/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.RealizationSafety

/-!
# Checking one safety goal during realization

[Reusing a read](ComplexityDocs/Verification/BufferAccess.html) ·
[Argument ranges](ComplexityDocs/Verification/Arguments.html) ·
[Traversal premises](ComplexityDocs/Verification/TraversalSafety.html)

Use `ram_source_safe` on a remaining word bound or buffer access after
`ram_source_realize`. It must close the entire goal. If the needed fact
comes from an invariant or a family of bounds, give its instance with
`ram_source_safe using [proofTerm, ...]`. The examples follow the checks
for incrementing one cell. They assume the caller has already proved
the relevant observations.
-/

namespace ComplexityDocs.Verification.RealizationSafety

open Complexity.Language Ram.LanguageCompiler

variable {xs : Buffer .nat} {heap : Heap} {i w value : Nat}

/-!
## Read the cell

A read needs both a successful access and a range for the result.
Here the author selects the bound at the current index. The stronger
successor bound also covers the original value.
-/

example (a : Array Nat) (seen : xs.Contents heap a) (inside : i < a.size)
    (room : ∀ j (hj : j < a.size), a[j] + 1 < 2 ^ w) :
    ∃ v, heap.read xs i = .ok v ∧ v < 2 ^ w := by
  fail_if_success ram_source_safe using [seen.read inside]
  ram_source_safe using [seen.read inside, room i inside]

/-!
## Match a fresh read to the known value

The realization rule can introduce a fresh `value`. Its own word bound
allows the largest word, whose successor overflows. Two successful reads
of the same cell identify `value` with `known`, so the bound on
`known + 1` applies. A read from an earlier heap, another view or another
index cannot establish that equality on its own.
-/

example (earlier : Heap) (ys : Buffer .nat) (j known : Nat)
    (loaded : heap.read xs i = .ok value) (_fits : value < 2 ^ w)
    (_stale : earlier.read xs i = .ok known)
    (_otherView : heap.read ys i = .ok known)
    (_otherIndex : heap.read xs j = .ok known)
    (current : heap.read xs i = .ok known) (room : known + 1 < 2 ^ w) :
    value + 1 < 2 ^ w := by
  fail_if_success
    clear current
    ram_source_safe using [_stale, _otherView, _otherIndex, _fits]
  fail_if_success
    clear room
    ram_source_safe using [current, loaded, _fits]
  ram_source_safe

/-!
The matching read may arrive later. Here the author supplies it from
the current view only when the successor goal appears.
-/

example (a : Array Nat) (inside : i < a.size) (seen : xs.Contents heap a)
    (loaded : heap.read xs i = .ok value) (room : a[i] + 1 < 2 ^ w) :
    value + 1 < 2 ^ w := by
  ram_source_safe using [seen.read inside]

/-!
## Write after a call

The helper's postcondition identifies the returned heap. The successful
read then justifies a write at the same view and index. This goal only
asks for a resulting heap. The new value's word range is checked separately.
-/

example (returned : Heap) (next : Nat) (loaded : heap.read xs i = .ok value)
    (post : next = value + 1 ∧ returned = heap) :
    ∃ finish, returned.write xs i next = .ok finish := by
  fail_if_success
    rcases post with ⟨result, -⟩
    ram_source_safe using [loaded]
  ram_source_safe

/-!
## Keep unresolved goals intact

At width zero the literal one does not fit. Even if the first conjunct
is available, the tactic must reject the whole goal when the second
lacks evidence. For an unrelated proposition, use its own proof.
-/

example (positive : 0 < w) : 1 < 2 ^ w := by
  fail_if_success
    clear positive
    ram_source_safe
  ram_source_safe

example (fits : i < 2 ^ w) (positive : 0 < w) :
    i < 2 ^ w ∧ 1 < 2 ^ w := by
  fail_if_success
    clear positive
    ram_source_safe
  ram_source_safe

example (positive : 0 < w) : (if i < xs.length then 1 else 0) < 2 ^ w := by
  ram_source_safe

/-!
Choose witnesses explicitly. Here the bound contains an unresolved
number, so the tactic leaves the choice of zero to the final proof.
-/

example : ∃ n : Nat, n < 2 ^ w := by
  refine ⟨?n, ?range⟩
  case' range => fail_if_success ram_source_safe
  case n => exact 0
  ram_source_safe

example (P : Prop) (prove : Unit → P) : P := by
  fail_if_success
    clear prove
    ram_source_safe
  exact prove ()

end ComplexityDocs.Verification.RealizationSafety
