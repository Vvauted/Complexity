/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall

/-!
# Looking up a position in two concatenated views

The first call determines the split point. The caller never materializes
the concatenation or even adds the two lengths in a machine word.
-/

open Complexity.Language Ram.LanguageCompiler

namespace MeasuredGuards

/-- The split-point helper and lookup entry. -/
abbrev signatures : List Signature :=
  [⟨[.buffer .nat], .nat⟩, ⟨[.buffer .nat, .nat, .buffer .nat], .nat⟩]

/-- Position of the length helper. -/
abbrev splitSlot : Fin signatures.length := ⟨0, by decide⟩

/-- Position of the lookup entry. -/
abbrev lookupSlot : Fin signatures.length := ⟨1, by decide⟩

/-- Query the first length, then load from the selected view. -/
def program : Program signatures where
  body := Fin.cases
    (.letPrim (.length (.var .here)) (.ret (.var .here)))
    (Fin.cases
      (.call splitSlot (.cons (.var .here) .nil)
        (.letPrim (.lt (.var (.there (.there .here))) (.var .here))
          (.ite (.var .here)
            (.read (.var (.there (.there .here))) (.var (.there (.there (.there .here))))
              (.ret (.var .here)))
            (.letPrim (.sub (.var (.there (.there (.there .here)))) (.var (.there .here)))
              (.read (.var (.there (.there (.there (.there (.there .here)))))) (.var .here)
                (.ret (.var .here)))))))
      (fun i => Fin.elim0 i))

/-- The split point is the first length, with no change to the heap. -/
theorem split_total : FunctionTotal program splitSlot (fun _ _ => True)
    (fun args h v last => v = args.head.length ∧ last = h) := by
  intro args h _
  exact ⟨_, _, .letPrim (.ret _ _), rfl, rfl⟩

variable {w limit cursor : Nat} {xs ys : Buffer .nat} {h : Heap}

/-- The helper uses no nested calls or arena space. -/
theorem split_run (fits : xs.length < 2 ^ w) :
    ArenaReturns program w limit 0 (program.body splitSlot)
      ⟨.cons (τ := .buffer .nat) xs .empty, h⟩ cursor cursor 6 := by
  apply ArenaReturns.mono
  · arena_return_step
  · exact Nat.le_refl _

/-- The bound includes the helper invocation and the larger branch envelope. -/
theorem lookup_run {i : Nat} {a b : Array Nat}
    (left : xs.Contents h a) (right : ys.Contents h b)
    (leftSmall : ∀ j (hj : j < a.size), a[j] < 2 ^ w)
    (rightSmall : ∀ j (hj : j < b.size), b[j] < 2 ^ w)
    (xf : xs.length < 2 ^ w) (yf : ys.length < 2 ^ w)
    (idx : i < 2 ^ w) (inside : i < a.size + b.size) :
    ArenaReturns program w limit 1 (program.body lookupSlot)
      ⟨.cons (τ := .buffer .nat) xs (.cons (τ := .nat) i (.cons (τ := .buffer .nat) ys .empty)), h⟩
      cursor cursor (callCost program splitSlot 8 + 23) := by
  have size := left.size_eq
  apply ArenaReturns.mono
  · arena_call +guards using (split_run xf), split_total
    · fail_if_success have : xs.length ≤ i := by omega
      have bound : i < a.size := by omega
      apply ArenaReturns.read
      · exact left.read bound
      · exact xf
      · exact leftSmall _ bound
      · apply ArenaReturns.ret
        exact leftSmall _ bound
    · fail_if_success have : i < xs.length := by omega
      fail_if_success have : i - xs.length < b.size := by clear inside; omega
      have bound : i - xs.length < b.size := by omega
      apply ArenaReturns.read
      · exact right.read bound
      · exact yf
      · exact rightSmall _ bound
      · apply ArenaReturns.ret
        exact rightSmall _ bound
  · exact Nat.le_refl _

end MeasuredGuards
