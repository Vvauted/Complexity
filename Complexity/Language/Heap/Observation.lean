/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellObservation

/-!
# Element properties of observed buffers

An observation relates the element at a valid index to the result of a
successful read on the same heap. A property of every element applies
even when the index bound is only known from the read itself.
-/

namespace Complexity.Language.Buffer

variable {τ : CellTy} {xs : Buffer τ} {h : Heap} {a : Array (CellValue τ)}

/-- Transfer a property of the selected element to the value returned by the read. -/
theorem Contents.read_property (obs : xs.Contents h a) {i : Nat} (hi : i < a.size)
    {P : CellValue τ → Prop} (known : P a[i]) :
    ∀ v, h.read xs i = .ok v → P v :=
  fun _ loaded => (Except.ok.inj ((obs.read hi).symm.trans loaded)) ▸ known

/-- A property of every element holds for every successful read of this view. -/
theorem Contents.read_forall (obs : xs.Contents h a) {P : CellValue τ → Prop}
    (known : ∀ i (hi : i < a.size), P a[i]) :
    ∀ i v, h.read xs i = .ok v → P v :=
  fun _ v loaded => Array.forall_getElem.mp known v (obs.read_mem loaded)

end Complexity.Language.Buffer
