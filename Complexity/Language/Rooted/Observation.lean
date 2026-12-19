/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame
import Complexity.Language.Rooted

/-!
# Recovering roots from successful heap observations

Array accesses check the entire view in the input heap. Use `Buffer.Valid.rooted`
to retain just the object identity. A node lookup establishes only the root of
the reference queried, without any assumption on links in the heap.
-/

namespace Complexity.Language

/-- A successful read certifies the whole borrowed view in the observed heap. -/
theorem Buffer.valid_of_read {τ : CellTy} {heap : Heap} {buffer : Buffer τ}
    {index : Nat} {value : CellValue τ} (loaded : heap.read buffer index = .ok value) :
    buffer.Valid heap := by
  obtain ⟨values, found, extent, _⟩ := Heap.read_eq_ok_iff.mp loaded
  exact ⟨values, found, extent⟩

/-- A successful write certifies its input view. Use `Buffer.Valid.write` for the output. -/
theorem Buffer.valid_of_write {τ : CellTy} {heap finish : Heap} {buffer : Buffer τ}
    {index : Nat} {value : CellValue τ} (written : heap.write buffer index value = .ok finish) :
    buffer.Valid heap := by
  obtain ⟨values, found, extent, _⟩ := Heap.write_eq_ok_iff.mp written
  exact ⟨values, found, extent⟩

/-- A typed node lookup roots the queried reference even for an opaque payload. -/
theorem NodeRef.rooted_of_node? {τ : CellTy} {heap : Heap} {ref : NodeRef τ}
    {payload : CellValue τ × Option (NodeRef τ)}
    (found : heap.node? τ ref.object = some payload) : ref.Rooted heap := by
  cases payload
  exact Heap.node_lt_size found

end Complexity.Language
