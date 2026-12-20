/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap

/-!
# Reading a selected element of a borrowed buffer

A successful optional lookup supplies both the index bound and the value
for a read on the heap where the buffer contents were observed.
-/

namespace Complexity.Language.Buffer

/-- Read the value selected by an optional lookup in the observed array. -/
theorem Contents.read_of_getElem?_eq_some {τ : CellTy} {buffer : Buffer τ} {heap : Heap}
    {a : Array (CellValue τ)} (seen : buffer.Contents heap a)
    {i : Nat} {x : CellValue τ} (selected : a[i]? = some x) :
    heap.read buffer i = .ok x := by
  obtain ⟨hi, value⟩ := Array.getElem?_eq_some_iff.mp selected
  rw [seen.read hi, value]

end Complexity.Language.Buffer
