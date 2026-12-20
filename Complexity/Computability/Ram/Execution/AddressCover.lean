/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Execution.Space

/-!
# Address covers for RAM executions

These lemmas bound physical addresses by intervals, combine access covers
across execution prefixes and preserve memory outside a write cover.
-/

namespace Ram

variable {w : Nat}

/-- Inclusion of natural intervals survives the map to machine addresses.
This direction needs no injectivity, even at a wrapping endpoint. -/
theorem addressInterval_subset {base size start count : Nat}
    (lower : start ≤ base) (upper : base + size ≤ start + count) :
    addressInterval w base size ⊆ addressInterval w start count := by
  intro address member
  obtain ⟨i, before, rfl⟩ := Finset.mem_image.mp member
  have := Finset.mem_range.mp before
  exact Finset.mem_image.mpr ⟨base + i - start, Finset.mem_range.mpr (by omega),
    by rw [Nat.add_sub_of_le (by omega)]⟩

/-- A pointwise address cap gives a cover, even if the cap exceeds the width. -/
theorem subset_initialSegment_of_lt {addresses : Finset (Word w)} {limit : Nat}
    (below : ∀ address ∈ addresses, address.toNat < limit) :
    addresses ⊆ initialSegment w limit := by
  intro address member
  exact Finset.mem_image.mpr ⟨address.toNat, Finset.mem_range.mpr (below address member),
    Word.ofNat_toNat_self address⟩

variable {code : Code} {start middle : State w} {n m : Nat} {region : Finset (Word w)}

/-- Cut only at the endpoint of a real prefix. Both parts use the same cover. -/
theorem Exec.heapAccesses_subset_add (run : Exec code n start middle)
    (first : heapAccesses code n start ⊆ region)
    (rest : heapAccesses code m middle ⊆ region) :
    heapAccesses code (n + m) start ⊆ region := by
  rw [heapAccesses_add run]
  exact Finset.union_subset first rest

/-- Lift a one-step access invariant through an actual execution of any length.
The invariant is checked on the real successor, including register updates. -/
theorem Exec.heapAccesses_subset_of_invariant (run : Exec code n start middle)
    (inv : State w → Prop) (initial : inv start)
    (preserved : ∀ s t, inv s → step code s = some t →
      inv t ∧ stepHeapAccesses code s ⊆ region) :
    heapAccesses code n start ⊆ region := by
  induction run with
  | refl => simp
  | cons transition _ ih =>
    obtain ⟨next, here⟩ := preserved _ _ initial transition
    rw [Nat.add_comm, heapAccesses_add (Exec.single transition), heapAccesses_one]
    exact Finset.union_subset here (ih next)

/-- A write cover gives a memory frame. A read-only address can lie outside
this cover while contributing to the physical footprint. -/
theorem Exec.mem_eq_of_writes_subset (run : Exec code n start middle)
    (writes : heapWrites code n start ⊆ region) {address : Word w}
    (outside : address ∉ region) : middle.mem address = start.mem address :=
  run.mem_eq_of_not_written (fun written => outside (writes written))

end Ram
