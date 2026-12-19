/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Heap.CellUpdate
import Std.Tactic.Do

/-!
# Returning the smaller value from a guarded write

Both exits report the value visible in the final heap. The frame protects
all other absolute cells, including those observed through overlapping views.
-/

namespace Complexity.Language.Examples.GuardedWrite

open scoped Part.TotalCorrectness

source_program Implementation where
  def replace (xs : Buffer Nat) (i : Nat) (replacement : Nat) : Nat := do
    let current ← xs.get i
    if current ≤ replacement then
      return current
    else
      xs.set i replacement
      return replacement

/-- The returned minimum is also the new value at the only possible destination. -/
def effect (a : Array Nat) (xs : Buffer .nat) (i replacement : Nat)
    (h : Heap) (out : Nat) (finish : Heap) : Prop :=
  ∃ hi : i < a.size, out = min a[i] replacement ∧ xs.CellUpdate h finish a i hi out

/-- An in-bounds call terminates and establishes the single-cell frame on either exit. -/
theorem replace_total (a : Array Nat) :
    Implementation.replace_contract (fun xs i _ h => xs.Contents h a ∧ i < a.size)
      (effect a) := by
  apply (Implementation.replace_contract_iff_triple _ _).mpr
  intro xs i replacement h
  rw [Implementation.replace_eq]
  mvcgen
  rename_i entry pre
  obtain ⟨rfl, observed, hi⟩ := pre
  refine ⟨a, hi, observed, ?_⟩
  mvcgen
  · rename_i keep
    exact ⟨hi, (Nat.min_eq_left (of_decide_eq_true keep)).symm,
      Buffer.CellUpdate.unchanged observed hi⟩
  · rename_i change
    have lt : replacement < a[i] := by simpa using change
    refine ⟨a, hi, observed, ?_⟩
    intro finish written _
    mvcgen
    exact ⟨hi, (Nat.min_eq_right lt.le).symm, Buffer.CellUpdate.of_write observed written⟩

/-- The same handle still sees the first cell, but cannot describe the old array. -/
example (h : Heap) :
    let (xs, start) := h.alloc (τ := .nat) 2 7
    ∃ finish, Implementation.replace xs 1 3 start = Part.some (.ok 3, finish) ∧
      xs.Contents finish #[7, 3] ∧ ¬xs.Contents finish #[7, 7] := by
  have seen := h.alloc_contents (τ := .nat) 2 7
  obtain ⟨out, finish, run, _, rfl, update⟩ :=
    (Implementation.replace_total_iff _ _).mp (replace_total #[7, 7]) _ 1 3 _ ⟨seen, by decide⟩
  refine ⟨finish, run, update.contents, fun stale => ?_⟩
  exact (by decide : (#[7, 3] : Array Nat) ≠ #[7, 7]) (update.contents.unique stale)

end Complexity.Language.Examples.GuardedWrite
