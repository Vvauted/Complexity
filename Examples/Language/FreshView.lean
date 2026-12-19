/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Effects.Heap
import Std.Tactic.Do

/-!
# Sampling an initialized buffer returned by an imported function

The constructor describes the view in the heap it returns. The reader
uses that observation only on the path where the first cell exists.
-/

namespace Complexity.Language.Examples.FreshView

open scoped Part.TotalCorrectness

source_program Factory where
  def fill (n : Nat) (v : Nat) : Buffer Nat := do
    let xs ← Buffer.alloc n v
    return xs

source_program Reader importing Factory where
  def sample (n : Nat) (v : Nat) : Nat := do
    let xs ← Factory.fill n v
    if 0 < n then
      let a ← xs.get 0
      return a
    else
      return 0

/-- The new view observes all initialized cells, including the empty array. -/
theorem fill_total :
    Factory.fill_contract (fun _ _ _ => True)
      (fun n v _ xs finish => xs.Contents finish (Array.replicate n v)) := by
  apply (Factory.fill_contract_iff_triple _ _).mpr
  intro n v heap
  rw [Factory.fill_eq]
  mvcgen
  simp_all

/-- The empty path needs no read. A positive length justifies the first read. -/
theorem sample_total :
    Reader.sample_contract (fun _ _ _ => True)
      (fun n v _ out _ => out = if n = 0 then 0 else v) := by
  apply (Reader.sample_contract_iff_triple _ _).mpr
  intro n v heap
  have fill := Factory.fill_spec fill_total
  rw [Reader.sample_eq]
  mvcgen [fill]
  refine ⟨trivial, ?_⟩
  intro xs finish seen
  mvcgen
  · rename_i positive
    have hn : 0 < n := of_decide_eq_true positive
    refine ⟨Array.replicate n v, by simpa using hn, seen, ?_⟩
    mvcgen
    simp [Nat.ne_of_gt hn]
  · rename_i empty
    have hn : n = 0 := by simpa using empty
    simp [hn]

end Complexity.Language.Examples.FreshView
