/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep

/-!
# Reading an observed buffer in an arena proof

The successful read gives a valid index into the current view. Its contents
identify the loaded cell, so a range proof about the mathematical array
applies to the actual continuation, including branches on the loaded value.
-/

namespace Complexity.Language

/-- Recover the view-relative index bound and the exact element from a read
at the observed heap. The view may start at any offset in its object. -/
theorem Buffer.Contents.getElem_of_read {kind : CellTy} {xs : Buffer kind} {heap : Heap}
    {a : Array (CellValue kind)} (observed : xs.Contents heap a)
    {i : Nat} {value : CellValue kind} (loaded : heap.read xs i = .ok value) :
    ∃ hi : i < a.size, value = a[i] := by
  obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp loaded
  have hi : i < a.size := by simpa only [observed.size_eq] using bound
  exact ⟨hi, Except.ok.inj (loaded.symm.trans (observed.read hi))⟩

end Complexity.Language

namespace Ram.LanguageCompiler

/-- On the read callback left by `arena_ready`, use `arena_read using obs, small`
with `obs : xs.Contents heap a` and, for natural cells,
`small : ∀ i (hi : i < a.size), a[i] < 2 ^ w`. For general cells, supply
`ValueFits w (kind.toValue a[i])` instead. Substitutes the observed element
and leaves its range in context for the continuation. Append `as hi` to
name the recovered index bound. -/
syntax "arena_read" " using " term ", " term (" as " ident)? : tactic

macro_rules
  | `(tactic| arena_read using $observed, $small $[as $bound]?) => do
    let hi := bound.getD (← `(ident| hi))
    `(tactic| (
      intro value loaded
      obtain ⟨$hi, same⟩ := Complexity.Language.Buffer.Contents.getElem_of_read $observed loaded
      subst value
      have fits := ($small) _ $hi
      intro _ _ _
      refine ⟨fits, ?_⟩))

end Ram.LanguageCompiler
