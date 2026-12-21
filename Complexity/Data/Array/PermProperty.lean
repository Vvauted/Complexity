/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Init.Data.Array.Perm

/-!
# Element properties under array permutations
-/

/-- A permutation preserves any property shared by all entries. -/
theorem Array.Perm.forall_getElem {α : Type u} {a b : Array α} (perm : a.Perm b)
    {P : α → Prop} (known : ∀ i (hi : i < a.size), P a[i]) :
    ∀ i (hi : i < b.size), P b[i] :=
  Array.forall_getElem.mpr fun v hv => Array.forall_getElem.mp known v (perm.mem_iff.mpr hv)
