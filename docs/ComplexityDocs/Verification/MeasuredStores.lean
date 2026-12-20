/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Language.Syntax
import Complexity.Language.Eval.Simp

/-!
# Write through one view and read through another

[Measured returns](ComplexityDocs/Verification/ReturnStep.html) ·
[Heap frames](ComplexityDocs/Verification/FrameAutomation.html)

Two Boolean views may start at different offsets. The program writes
one bit and reads it back through the second view. The caller proves
that both indices select the same cell of the same object.
-/

namespace ComplexityDocs.Verification.MeasuredStores

open Complexity.Language Ram.LanguageCompiler

source_program Flags where
  def publish (dst : Buffer Bool) (i : Nat) (bit : Bool) (src : Buffer Bool) (j : Nat) : Bool := do
    dst.set i bit
    let current ← src.get j
    return current

/-!
## Establish the result without a budget

The destination supplies a successful write. The other view is valid
at entry, so `Heap.read_write_alias` determines the read at the heap
returned by that write. Keep both equations together for the price proof.
-/

private theorem published {dst src : Buffer .bool} {i j : Nat} {bit : Bool}
    {h : Heap} {a b : Array Bool} (destination : dst.Contents h a) (reader : src.Contents h b)
    (inside : i < a.size) (valid : j < b.size) (obj : dst.object = src.object)
    (cell : dst.offset + i = src.offset + j) :
    ∃ finish, (h.write dst i bit = .ok finish ∧ finish.read src j = .ok bit) ∧
      dst.Contents finish (a.set i bit inside) ∧
      Flags.publish dst i bit src j h = Part.some (.ok bit, finish) := by
  obtain ⟨finish, written, updated⟩ := destination.write_exists inside bit
  have loaded := Heap.read_write_alias written reader.valid obj
    (valid.trans_eq reader.size_eq) cell
  refine ⟨finish, ⟨written, loaded⟩, updated, ?_⟩
  rw [Flags.publish_eq]
  simp [source_eval, written, loaded]

/-!
## Infer the price from the same accesses

`arena_return_step +access using [accesses]` exposes both equations.
It checks the payload before following the store to its actual heap.
The pass reuses both length bounds and the bit's encoding range.
With separate local equations, `arena_return_step +access` suffices.

The rejection checks keep the original goal. Read-only mode stops at
the store. The old read, a store of the opposite bit at the same index,
a missing reader length bound and a zero price each prevent completion.
-/

private def price : { bound : Nat // ∀ {w limit cursor : Nat} {dst src : Buffer .bool}
    {i j : Nat} {bit : Bool} {h : Heap} {a b : Array Bool},
    dst.Contents h a → src.Contents h b → i < a.size → j < b.size →
    dst.object = src.object → dst.offset + i = src.offset + j →
    dst.length < 2 ^ w → src.length < 2 ^ w → ValueFits w (τ := .bool) bit →
    ArenaReturns Flags.program w limit 0 Flags.publishBody
      ⟨Flags.publish_args dst i bit src j, h⟩ cursor cursor bound } := ⟨_, by
  intro w limit cursor dst src i j bit h a b destination reader inside valid obj cell
    dstFits srcFits fits
  obtain ⟨finish, accesses, _, _⟩ :=
    published (bit := bit) destination reader inside valid obj cell
  fail_if_success solve | arena_return_step +reads using [accesses]
  fail_if_success solve
    | have written := accesses.1
      clear accesses
      arena_return_step +access using [reader.read valid]
  fail_if_success solve
    | clear accesses
      obtain ⟨_, wrong, _, _⟩ := published (bit := !bit) destination reader inside valid obj cell
      arena_return_step +access using [wrong]
  fail_if_success solve
    | clear srcFits
      arena_return_step +access using [accesses]
  fail_if_success solve
    | refine ArenaReturns.mono (bound := 0) (larger := 0) ?_ (Nat.le_refl _)
      arena_return_step +access using [accesses]
  arena_return_step +access using [accesses]⟩

/-!
The store and its sequencing jump precede the read and the Boolean
return. This is a body bound with the original cursor. The outer
invocation and initialization are separate.
-/

example : price.val = writeCodeSize + 2 + (readCodeSize + (2 * fieldCount .bool + 2)) := rfl

/-!
## Read through a shifted view

Here the reader starts one cell later than the writer. Its index `j`
selects the cell written at `j + 1`. When only the write is available,
`+frame` tries the stored bit and proves the read on the returned heap.
The reader's contents supply validity. The offset and range facts justify
the actual location. Without the shift, even a successful old read leaves
the effect of the write unknown.
-/

private theorem shifted {w limit cursor : Nat} {dst src : Buffer .bool}
    {j : Nat} {bit : Bool} {h : Heap} {a b : Array Bool}
    (destination : dst.Contents h a) (reader : src.Contents h b)
    (inside : j + 1 < a.size) (valid : j < b.size) (obj : dst.object = src.object)
    (shift : src.offset = dst.offset + 1)
    (dstFits : dst.length < 2 ^ w) (srcFits : src.length < 2 ^ w)
    (fits : ValueFits w (τ := .bool) bit) :
    ArenaReturns Flags.program w limit 0 Flags.publishBody
      ⟨Flags.publish_args dst (j + 1) bit src j, h⟩ cursor cursor price.val := by
  obtain ⟨finish, written, _⟩ := destination.write_exists inside bit
  fail_if_success solve | arena_return_step +access
  fail_if_success solve
    | clear shift
      arena_return_step +access +frame using [reader.read valid]
  fail_if_success solve
    | clear obj
      arena_return_step +access +frame
  fail_if_success solve
    | clear valid
      arena_return_step +access +frame
  fail_if_success solve
    | clear srcFits
      arena_return_step +access +frame
  fail_if_success solve
    | clear fits
      arena_return_step +access +frame
  arena_return_step +access +frame

end ComplexityDocs.Verification.MeasuredStores
