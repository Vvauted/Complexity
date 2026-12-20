/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Complete.Semantics

/-!
# Nearest keys on unsuccessful splay searches

At each descent the skipped keys lie beyond both the query and the eventual
focus. Thus no stored key lies strictly between them. The history corollary
uses the identifier decoded from the halted call to observe this neighbor
in the original key set, even after earlier calls have rearranged the tree.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

/-- On a nonempty BST the last visited key belongs to the tree, and the open
interval between that key and the query contains no key of the tree. -/
theorem searchFocus_no_gap (key : Nat → Nat) (query : Nat) (tree : Tree Nat)
    (ordered : (tree.inorder.map key).Pairwise (· < ·)) (nonempty : tree ≠ .nil) :
    let last := key (root (searchFocus key query tree))
    last ∈ tree.inorder.map key ∧
      ∀ x ∈ tree.inorder.map key, x ≤ min query last ∨ max query last ≤ x := by
  induction tree with
  | nil => exact (nonempty rfl).elim
  | node id a b ihLeft ihRight =>
    simp only [Tree.inorder, List.map_append, List.map_cons, List.pairwise_append,
      List.pairwise_cons] at ordered
    obtain ⟨leftOrder, ⟨above, rightOrder⟩, cross⟩ := ordered
    have below : ∀ x ∈ a.inorder.map key, x < key id :=
      fun x hx => cross x hx (key id) (by simp)
    simp only [Tree.inorder, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rcases lt_trichotomy query (key id) with lt | eq | gt
    · by_cases ha : a = .nil
      · subst a
        rw [searchFocus_left_nil key query id b lt]
        refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro x (hx | rfl | hx)
        · simp at hx
        · exact Or.inr (max_le lt.le le_rfl)
        · exact Or.inr (max_le (lt.trans (above x hx)).le (above x hx).le)
      rw [searchFocus_left key query id a b lt ha]
      obtain ⟨mem, gap⟩ := ihLeft leftOrder ha
      have bound := max_le lt.le (below _ mem).le
      refine ⟨Or.inl mem, ?_⟩
      rintro x (hx | rfl | hx)
      · exact gap x hx
      · exact Or.inr bound
      · exact Or.inr (bound.trans (above x hx).le)
    · rw [searchFocus_of_eq key query id a b eq.symm]
      refine ⟨Or.inr (Or.inl rfl), ?_⟩
      intro x _
      simpa only [root, eq, min_self, max_self] using le_total x (key id)
    · by_cases hb : b = .nil
      · subst b
        rw [searchFocus_right_nil key query id a gt]
        refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro x (hx | rfl | hx)
        · exact Or.inl (le_min ((below x hx).trans gt).le (below x hx).le)
        · exact Or.inl (le_min gt.le le_rfl)
        · simp at hx
      rw [searchFocus_right key query id a b gt hb]
      obtain ⟨mem, gap⟩ := ihRight rightOrder hb
      have bound := le_min gt.le (above _ mem).le
      refine ⟨Or.inr (Or.inr mem), ?_⟩
      rintro x (hx | rfl | hx)
      · exact Or.inl ((below x hx).le.trans bound)
      · exact Or.inl bound
      · exact gap x hx

/-- On a miss the stopped machine returns a nonzero identifier. Its key in
the stopped memory is the greatest original key below the query or the
least original key above it. No new launch or cost hypotheses are needed. -/
theorem miss_boundary {w heapLimit count : Nat} {placement : Nat → Ram.Word w}
    {key queries : Nat → Nat} {keys left right : Buffer .nat}
    {initialTree : Tree Nat} {initialHeap : Heap} {initialEntry : Ram.Source.State w}
    (history : SplayRunHistory heapLimit placement key keys left right queries
      count initialTree initialHeap initialEntry)
    (ordered : (initialTree.inorder.map key).Pairwise (· < ·))
    (nonempty : initialTree ≠ .nil) (i : Nat) (hi : i < count)
    (miss : queries i ∉ initialTree.inorder.map key) :
    ∃ id : Nat,
      (Ram.LocalCompiler.Function.returnedValues 1 (history.targets i)).map (·.toNat) = [id] ∧
      id ≠ 0 ∧
      let value := ((history.targets i).mem
        (Ram.arrayAddr (bufferRef placement keys).base id)).toNat
      value ∈ initialTree.inorder.map key ∧
        ((value < queries i ∧ ∀ x ∈ initialTree.inorder.map key, x < queries i → x ≤ value) ∨
         (queries i < value ∧ ∀ x ∈ initialTree.inorder.map key, queries i < x → value ≤ x)) := by
  have result := answers history ordered
  have nz := mt (result.empty i hi).mp nonempty
  have current : history.trees i ≠ .nil := by
    intro h
    apply nz
    rw [result.last i hi, h, searchFocus_nil, root]
  have gap := searchFocus_no_gap key (queries i) (history.trees i) (result.ordered i hi.le) current
  rw [result.inorder i hi.le] at gap
  obtain ⟨member, outside⟩ := gap
  refine ⟨_, result.returned i hi, nz, ?_⟩
  dsimp only
  rw [result.keyAt i hi nz, result.last i hi]
  refine ⟨member, ?_⟩
  rcases lt_trichotomy (key (root (searchFocus key (queries i) (history.trees i)))) (queries i)
    with lt | eq | gt
  · refine Or.inl ⟨lt, ?_⟩
    intro x hx hlt
    have := outside x hx
    omega
  · exact (miss (eq ▸ member)).elim
  · refine Or.inr ⟨gt, ?_⟩
    intro x hx hgt
    have := outside x hx
    omega

end Complexity.Language.Examples.Splay.Complete
