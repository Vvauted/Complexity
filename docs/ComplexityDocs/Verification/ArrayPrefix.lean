/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayPrefix

/-!
# Reading a preloaded array with trailing arguments

[Verification](ComplexityDocs/Verification.html) ·
[Argument ranges](ComplexityDocs/Verification/Arguments.html)

For an input `(xs, start, count)`, the first argument views all of `xs`.
The caller proves the chosen index is in bounds. The source read then
follows from the contents observation alone, independently of word width.
-/

namespace ComplexityDocs.Verification.ArrayPrefix

open Complexity.Program

example (xs : Array Nat) (start count : Nat) (inside : start < xs.size) :
    (Input.heap (xs, start, count)).read (Input.args (xs, start, count)).head start =
      .ok xs[start] :=
  (arrayPrefix_contents xs (start, count)).read inside

/-!
At an admitted width, reuse the same index proof to bound the value.
The length bound applies to the whole view even if the caller reads one cell.
-/

example (xs : Array Nat) (start count overhead w : Nat) (inside : start < xs.size)
    (admitted : width overhead (xs, start, count) ≤ w) :
    (Input.args (xs, start, count)).head.length < 2 ^ w ∧ xs[start] < 2 ^ w := by
  obtain ⟨length, cells⟩ := arrayPrefix_ranges admitted
  rw [arrayPrefix_length]
  exact ⟨length, cells start inside⟩

/-!
## Empty arrays still have a base

Two natural arguments leave the source heap empty. Appending a zero-length
array creates object zero and leaves the cursor at one. The encoded base
is bounded even at width zero. This inequality alone cannot justify a launch.
-/

example (start count w : Nat) :
    (RamInput.placement ((#[] : Array Nat), start, count) w 0).toNat ≤ 1 :=
  arrayPrefix_empty_base #[] (start, count) w rfl
    (id := 0) (obj := .buffer .nat #[]) rfl
    (Ram.LanguageCompiler.heapObjectWords_buffer_size _ (τ := .nat) #[])

example (x start count : Nat) : ¬ width 0 (#[x], start, count) ≤ 0 := by
  intro admitted
  exact (Nat.lt_irrefl 1) (arrayPrefix_ranges admitted).1

/-!
## A tail with its own object

With a second array the raw words still cover the first array, and the
cursor includes both reservations and the metadata cell. Even an empty
second array has a heap object, so the object-free premise of
`arrayPrefix_empty_base` fails. Its base needs separate evidence.
-/

example (xs ys : Array Nat) :
    xs.size ≤ (RamInput.words (xs, ys)).size ∧
      RamInput.cursor (xs, ys) = ys.size + 1 + xs.size ∧
      (Input.heap ys).objects ≠ #[] := by
  refine ⟨arrayPrefix_size_le_words xs ys, arrayPrefix_cursor xs ys, ?_⟩
  intro empty
  exact Nat.one_ne_zero (congrArg Array.size empty)

end ComplexityDocs.Verification.ArrayPrefix
