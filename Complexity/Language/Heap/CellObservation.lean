/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.FrameRead

/-!
# Read one cell through borrowed views

A successful read supplies exactly the array and index evidence needed
to invoke a contract stated on whole arrays. A callee may specify the
changed cell and frame all other cells without exposing the branch that
performed the write. On return a different view may name the same cell.
-/

namespace Complexity.Language.Heap

variable {τ : CellTy} {xs ys : Buffer τ} {i j : Nat} {a b : CellValue τ}
    {h finish : Heap}

/-- Recover a whole-array observation for the current view when a
callee requests one. The cell value is the one already read. -/
theorem contents_of_read (loaded : h.read xs i = .ok a) :
    ∃ values : Array (CellValue τ), ∃ hi : i < values.size,
      xs.Contents h values ∧ values[i] = a := by
  obtain ⟨values, found, extent, bound, _⟩ := read_eq_ok_iff.mp loaded
  have valid : xs.Valid h := ⟨values, found, extent⟩
  obtain ⟨view, seen⟩ := valid.contents
  have hi := bound.trans_eq seen.size_eq.symm
  exact ⟨view, hi, seen, Except.ok.inj ((seen.read hi).symm.trans loaded)⟩

/-- Equal physical locations agree at the same heap. The second view
needs its own validity and index bounds even when both offsets agree. -/
theorem read_of_location (loaded : h.read xs i = .ok a) (valid : ys.Valid h)
    (bound : j < ys.length)
    (same : (xs.object, xs.offset + i) = (ys.object, ys.offset + j)) :
    h.read ys j = .ok a := by
  obtain ⟨values, found, _, _, value⟩ := read_eq_ok_iff.mp loaded
  obtain ⟨other, otherFound, extent⟩ := valid
  have obj : xs.object = ys.object := congrArg Prod.fst same
  have cell : xs.offset + i = ys.offset + j := congrArg Prod.snd same
  rw [← obj, found] at otherFound
  obtain rfl := Option.some.inj otherFound
  apply read_eq_ok_iff.mpr
  refine ⟨values, by rw [← obj]; exact found, extent, bound, ?_⟩
  simpa only [cell] using value

/-- Observe a caller's previous read after a single-cell effect.
In the alias case the callee's postcondition supplies the new value.
The other branch uses only the footprint. -/
theorem PreservesOutside.read_after_cell
    (frame : PreservesOutside {(xs.object, xs.offset + i)} h finish)
    (now : finish.read xs i = .ok a) (prior : h.read ys j = .ok b) :
    finish.read ys j = .ok
      (if (xs.object, xs.offset + i) = (ys.object, ys.offset + j) then a else b) := by
  split
  · rename_i same
    obtain ⟨values, found, extent, bound, _⟩ := read_eq_ok_iff.mp prior
    have valid : ys.Valid h := ⟨values, found, extent⟩
    exact read_of_location now (valid.mono frame.shape) bound same
  · rename_i different
    exact frame.read_of_ne prior different

end Complexity.Language.Heap

/-- A successful read belongs to the observed view even when the caller
does not have an index proof available beforehand. -/
theorem Complexity.Language.Buffer.Contents.read_mem
    {kind : Complexity.Language.CellTy} {xs : Complexity.Language.Buffer kind}
    {heap : Complexity.Language.Heap} {a : Array (Complexity.Language.CellValue kind)}
    (seen : xs.Contents heap a) {i : Nat} {value : Complexity.Language.CellValue kind}
    (loaded : heap.read xs i = .ok value) : value ∈ a := by
  obtain ⟨_, valid, current, rfl⟩ := Complexity.Language.Heap.contents_of_read loaded
  rw [seen.unique current]
  exact Array.getElem_mem _
