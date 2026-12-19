/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Execution.Space

/-!
# Common address covers for physical RAM footprints

`ram_footprint [facts]` proves an inclusion. Supply subset proofs and actual
`Ram.Exec` prefixes to cut sums of transition counts. With `within cover`, it
bounds a cardinality by first proving inclusion in that one cover. A union
in the footprint is split before counting, so overlapping phases can share
any part of the cover. A union in the cover is charged additively.

The tactic uses no per-transition price. It can bound writes by accesses,
never accesses by writes. Execution, termination and the choice of cover
remain separate obligations.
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

namespace Footprint

variable {a b c : Finset (Word w)} {i j : Nat}

theorem left (h : a ⊆ b) : a ⊆ b ∪ c := h.trans Finset.subset_union_left
theorem right (h : a ⊆ c) : a ⊆ b ∪ c := h.trans Finset.subset_union_right

theorem writes (h : heapAccesses code n start ⊆ a) : heapWrites code n start ⊆ a :=
  (heapWrites_subset_accesses _ _ _).trans h

theorem seed_left (h : addressInterval w 0 i ⊆ a) : initialSegment w i ⊆ a := by
  simpa only [initialSegment, addressInterval, Nat.zero_add] using h

theorem seed_right (h : a ⊆ addressInterval w 0 i) : a ⊆ initialSegment w i := by
  simpa only [initialSegment, addressInterval, Nat.zero_add] using h

theorem card_union (ha : a.card ≤ i) (hb : b.card ≤ j) : (a ∪ b).card ≤ i + j :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)

theorem card_le (cover : Finset (Word w)) (contained : a ⊆ cover)
    (size : cover.card ≤ i) (budget : i ≤ j) : a.card ≤ j :=
  (Finset.card_le_card contained).trans (size.trans budget)

end Footprint

/-- Prove physical inclusion from subset facts or real execution cuts.
Add `within cover` for a word or cardinality bound. Each path through the
footprint can use each supplied fact once. Intervals widen by endpoint
inequalities, with a common frame size factored out when needed. -/
syntax "ram_footprint" "[" term,* "]" (&"within" term)? : tactic

macro_rules
  | `(tactic| ram_footprint [$facts:term,*] within $cover) =>
      `(tactic| (
        apply Ram.Footprint.card_le $cover
        · ram_footprint [$facts,*]
        · repeat' first
            | apply Ram.Footprint.card_union
            | exact Ram.addressInterval_card_le _ _ _
            | exact Ram.initialSegment_card_le _ _
            | exact le_of_eq Finset.card_empty
            | exact le_of_eq (Finset.card_singleton _)
            | exact Nat.le_refl _
        · first | exact Nat.le_refl _ | omega))
  | `(tactic| ram_footprint [$facts:term,*]) => do
      -- Consume a fact at most once per branch, including cyclic subset hints.
      let hints := facts.getElems
      let mut useFact ← `(tactic| fail "no matching footprint fact")
      for i in [:hints.size] do
        let fact := hints[i]!
        let rest := hints.eraseIdx! i
        useFact ← `(tactic| first
          | (apply Finset.Subset.trans $fact
             ram_footprint [$rest,*])
          | ((with_reducible apply Ram.Exec.heapAccesses_subset_add $fact) <;>
              ram_footprint [$rest,*])
          | $useFact:tactic)
      -- The union and seed rules can expose compiled program wrappers.
      -- Keep the writes rule reducible-only to avoid evaluating a trace
      -- while trying to distinguish heapWrites from heapAccesses.
      `(tactic| first
        | with_reducible exact Finset.Subset.refl _
        | with_reducible exact Finset.empty_subset _
        | (apply Finset.union_subset <;> ram_footprint [$facts,*])
        | $useFact:tactic
        | (with_reducible apply Ram.Footprint.writes
           ram_footprint [$facts,*])
        | (apply Ram.Footprint.seed_left
           ram_footprint [$facts,*])
        | (with_reducible apply Ram.Footprint.seed_right
           ram_footprint [$facts,*])
        | ((with_reducible apply Ram.addressInterval_subset) <;>
            first | omega | (apply Nat.add_le_add_left; apply Nat.mul_le_mul_right; omega))
        | (with_reducible apply Ram.Footprint.left
           ram_footprint [])
        | (with_reducible apply Ram.Footprint.right
           ram_footprint [])
        | fail "ram_footprint could not establish containment in the proposed cover")

end Ram
