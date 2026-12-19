/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame

/-!
# Predicates on successful reads through possible aliases

A write preserves a predicate on successful reads when the replacement also
satisfies it. The load supplies its own access conditions. For exact frames
on known misses use `Heap.read_write_of_disjoint` or `Heap.read_write_of_type_ne`.
-/

namespace Complexity.Language.Heap

/-- Recover the exact prior read on a known miss, without constraining the stored value. -/
theorem read_before_of_miss {h h' : Heap} {τ σ : CellTy} {ys : Buffer τ} {xs : Buffer σ}
    {j i : Nat} {x : CellValue τ} {v : CellValue σ} (written : h.write ys j x = .ok h')
    (loaded : h'.read xs i = .ok v)
    (miss : τ ≠ σ ∨ ys.Disjoint xs ∨ (ys.object, ys.offset + j) ≠ (xs.object, xs.offset + i)) :
    h.read xs i = .ok v := by
  suffices frame : h'.read xs i = h.read xs i from frame.symm.trans loaded
  rcases miss with different | separated | distinct
  · exact read_write_of_type_ne written different
  · exact read_write_of_disjoint written separated
  · exact read_write_of_ne_location written distinct

variable {h h' : Heap} {kind : CellTy} {xs ys : Buffer kind} {i j : Nat}
  {x v : CellValue kind}

/-- A successful load at the written location returns the stored value,
even through a different view. The load establishes the view's validity. -/
theorem read_after_hit (written : h.write ys j x = .ok h')
    (loaded : h'.read xs i = .ok v)
    (hit : (ys.object, ys.offset + j) = (xs.object, xs.offset + i)) : v = x := by
  obtain ⟨obj, cell⟩ := Prod.mk.inj hit
  obtain ⟨old, found, _⟩ := write_eq_ok_iff.mp written
  rw [obj] at found
  obtain ⟨current, lookup, size⟩ := (shapeExtends_write written).objects found
  obtain ⟨values, readFound, extent, bound, _⟩ := read_eq_ok_iff.mp loaded
  have eq : values = current := Option.some.inj (readFound.symm.trans lookup)
  rw [eq, size] at extent
  exact Except.ok.inj (loaded.symm.trans
    (read_write_alias written ⟨old, found, extent⟩ obj bound cell))

/-- On a known hit, the stored predicate suffices regardless of the previous contents. -/
theorem read_write_pred_hit (P : CellValue kind → Prop) (written : h.write ys j x = .ok h')
    (loaded : h'.read xs i = .ok v) (stored : P x)
    (hit : (ys.object, ys.offset + j) = (xs.object, xs.offset + i)) : P v :=
  (read_after_hit written loaded hit).symm ▸ stored

/-- A successful load sees either the previous result at that view and index
or the stored value, even when the views overlap. -/
theorem read_write_cases (written : h.write ys j x = .ok h')
    (loaded : h'.read xs i = .ok v) : h.read xs i = .ok v ∨ v = x := by
  by_cases same : (ys.object, ys.offset + j) = (xs.object, xs.offset + i)
  · exact Or.inr (read_after_hit written loaded same)
  · exact Or.inl (read_before_of_miss written loaded (.inr (.inr same)))

/-- Transfer a predicate using only the prior observation for the actual result. -/
theorem read_write_pred (P : CellValue kind → Prop) (written : h.write ys j x = .ok h')
    (loaded : h'.read xs i = .ok v) (stored : P x) (prior : h.read xs i = .ok v → P v) :
    P v :=
  (read_write_cases written loaded).elim prior fun hit => hit.symm ▸ stored

/-- Transport a view's contract for all successful reads across a typed store. -/
theorem read_write_forall (P : CellValue kind → Prop) (written : h.write ys j x = .ok h')
    (stored : P x) (prior : ∀ i v, h.read xs i = .ok v → P v) :
    ∀ i v, h'.read xs i = .ok v → P v :=
  fun i v loaded => read_write_pred P written loaded stored (prior i v)

end Complexity.Language.Heap
