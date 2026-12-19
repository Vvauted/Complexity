/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Verification
import Complexity.Language.Heap.Frame
import Std.Tactic.Do

/-!
# Buffer actions from a single successful read

Use `mvcgen_cells` when the invariant observes one cell.
The registered rules still use whole-array contents.
-/

namespace Complexity.Language.Buffer

open scoped Part.TotalCorrectness

/-- Bind the observed value and continue on the same heap. -/
theorem readM_cell {kind : CellTy} (buffer : Buffer kind) (index : Nat)
    (post : Std.Do.PostCond (CellValue kind) (.except Fault (.arg Heap .pure))) :
    Std.Do.Triple (buffer.readM index)
      (fun heap => ⟨∃ value, heap.read buffer index = .ok value ∧
        (post.1 value heap).down⟩) post := by
  simp only [Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.pushExcept,
    Std.Do.PredTrans.pushArg, Part.TotalCorrectness.wp]
  intro heap ⟨value, observed, property⟩
  exact ⟨(.ok value, heap), Part.eq_some_iff.mp (readM_eq_ok observed), property⟩

/-- A read at the current heap justifies a write at the same index. The
continuation receives the actual write equation at the resulting heap. -/
theorem writeM_cell {kind : CellTy} (buffer : Buffer kind) (index : Nat)
    (value : CellValue kind)
    (post : Std.Do.PostCond Unit (.except Fault (.arg Heap .pure))) :
    Std.Do.Triple (buffer.writeM index value)
      (fun heap => ⟨∃ old, heap.read buffer index = .ok old ∧ ∀ finish,
        heap.write buffer index value = .ok finish →
        (post.1 () finish).down⟩) post := by
  simp only [Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.pushExcept,
    Std.Do.PredTrans.pushArg, Part.TotalCorrectness.wp]
  intro heap ⟨old, observed, property⟩
  obtain ⟨finish, written⟩ := Heap.write_exists_of_read observed value
  exact ⟨(.ok (), finish), Part.eq_some_iff.mp (writeM_eq_ok written),
    property finish written⟩

end Complexity.Language.Buffer

open Complexity.Language in
/-- Run `mvcgen` with cell observations in place of both array specifications
for this invocation only. -/
macro "mvcgen_cells" : tactic =>
  `(tactic| mvcgen [-Buffer.readM_spec, -Buffer.writeM_spec,
    Buffer.readM_cell, Buffer.writeM_cell])
