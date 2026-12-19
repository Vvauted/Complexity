/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellObservation
import Complexity.Language.Heap.CellUpdate

/-!
# Exchange two cells through borrowed views

Both values come from the initial heap. The second update observes its own
view at the heap reached by the first update, even when the views overlap.
-/

namespace Complexity.Language.Buffer.CellUpdate

/-- Two updates exchanging saved values preserve every cell outside their
combined footprint. Coincident destinations agree on the initial value. -/
theorem exchange {τ : CellTy} {xs ys : Buffer τ} {h middle finish : Heap}
    {a b b' : Array (CellValue τ)} {i j : Nat} {hi : i < a.size} {hj' : j < b'.size}
    (seen : ys.Contents h b) (hj : j < b.size)
    (first : xs.CellUpdate h middle a i hi b[j])
    (second : ys.CellUpdate middle finish b' j hj' a[i]) :
    finish.read xs i = .ok b[j] ∧ finish.read ys j = .ok a[i] ∧
      Heap.PreservesOutside ({(xs.object, xs.offset + i)} ∪ {(ys.object, ys.offset + j)})
        h finish := by
  refine ⟨?_, second.read, first.frame.trans_union second.frame⟩
  rw [second.frame.read_after_cell second.read first.read]
  split
  · rename_i same
    have prior := Heap.read_of_location (seen.read hj) first.before.valid first.index_lt_length same
    exact (first.before.read hi).symm.trans prior
  · rfl

end Complexity.Language.Buffer.CellUpdate
