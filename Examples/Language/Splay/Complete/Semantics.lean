/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Sequence

/-!
# Observable lookup results of a compiled splay history

The return word identifies the last visited node even on a miss. Its key is
read from the halted memory. Zero denotes an empty tree, and remains legal
as a key. Only preservation of the whole key view needs separation from the
link columns, since a representation alone says nothing about unused slots.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

variable {w heapLimit count : Nat} {placement : Nat → Ram.Word w}
    {key queries : Nat → Nat} {keys left right : Buffer .nat}
    {initialTree : Tree Nat} {initialHeap : Heap} {initialEntry : Ram.Source.State w}

/-- Observations at all boundaries and on each completed call. -/
structure Answers (history : SplayRunHistory heapLimit placement key keys left right queries
    count initialTree initialHeap initialEntry) : Prop where
  inorder : ∀ i, i ≤ count → (history.trees i).inorder = initialTree.inorder
  ordered : ∀ i, i ≤ count → ((history.trees i).inorder.map key).Pairwise (· < ·)
  represented : ∀ i, i ≤ count → Rep key keys left right (history.heaps i) (history.trees i)
  input : Input key keys left right initialTree initialHeap → ∀ i, i ≤ count →
    Input key keys left right (history.trees i) (history.heaps i)
  access : ∀ i, i < count → Access key (queries i) (history.trees i) (history.trees (i + 1))
  memory : ∀ i, i < count → HeapRep placement heapLimit (history.heaps (i + 1))
    (Ram.Source.State.ofRam (history.targets i))
  /-- Decoding the complete return list loses no high bits. -/
  returned : ∀ i, i < count →
    (Ram.LocalCompiler.Function.returnedValues 1 (history.targets i)).map (·.toNat) =
      [root (history.trees (i + 1))]
  last : ∀ i, i < count →
    root (history.trees (i + 1)) = root (searchFocus key (queries i) (history.trees i))
  empty : ∀ i, i < count → (root (history.trees (i + 1)) = 0 ↔ initialTree = .nil)
  hit : ∀ i, i < count →
    (root (history.trees (i + 1)) ≠ 0 ∧ key (root (history.trees (i + 1))) = queries i ↔
      queries i ∈ initialTree.inorder.map key)
  /-- The returned identifier indexes the actual key column after the call. -/
  keyAt : ∀ i, i < count → root (history.trees (i + 1)) ≠ 0 →
    ((history.targets i).mem (Ram.arrayAddr (bufferRef placement keys).base
      (root (history.trees (i + 1))))).toNat = key (root (history.trees (i + 1)))
  /-- Includes unused slots and the initial boundary, even for zero calls. -/
  keys_contents : keys.Disjoint left → keys.Disjoint right → ∀ {values : Array Nat},
    keys.Contents initialHeap values → ∀ i, i ≤ count →
      keys.Contents (history.heaps i) values ∧
      Ram.Source.ArrayAt heapLimit (bufferRef placement keys).base
        (objectWords w (τ := .nat) values).toList (history.entries i)

private theorem root_mem {tree : Tree Nat} (nz : root tree ≠ 0) :
    root tree ∈ tree.inorder := by
  cases tree <;> simp_all

private theorem root_eq_getD (tree : Tree Nat) : root tree = tree.root?.getD 0 := by
  cases tree <;> rfl

private theorem root_zero_iff {tree initial : Tree Nat} {heap : Heap}
    (rep : Rep key keys left right heap tree) (same : tree.inorder = initial.inorder) :
    root tree = 0 ↔ initial = .nil := by
  cases tree <;> cases initial <;> simp_all [Rep.node_iff]

private theorem root_range {tree : Tree Nat} {heap : Heap} {entry : Ram.Source.State w}
    (rep : Rep key keys left right heap tree) (memory : HeapRep placement heapLimit heap entry) :
    root tree < 2 ^ w := by
  by_cases hz : root tree = 0
  · rw [hz]
    exact Nat.two_pow_pos w
  obtain ⟨values, found, extent, bound, _⟩ := Heap.read_eq_ok_iff.mp (rep.read_key (root_mem hz))
  have fits := (memory.objects found).1.fits
  simp only [Array.length_toList, objectWords, Array.size_map] at fits
  omega

private theorem lookup_iff {tree final : Tree Nat} {query : Nat} {heap : Heap}
    (access : Access key query tree final) (rep : Rep key keys left right heap final)
    (ordered : (tree.inorder.map key).Pairwise (· < ·)) :
    (root final ≠ 0 ∧ key (root final) = query ↔ query ∈ tree.inorder.map key) := by
  constructor
  · rintro ⟨nz, rfl⟩
    rw [← access.inorder]
    exact List.mem_map_of_mem (root_mem nz)
  · intro found
    have matchKey := searchFocus_root_of_mem key query tree ordered found
    rw [← access.root_eq] at matchKey
    cases final with
    | nil => simp at matchKey
    | node id a b => exact ⟨(Rep.node_iff.mp rep).1, Option.some.inj matchKey⟩

/-- Search semantics follow from the history and initial BST order alone. -/
theorem answers (history : SplayRunHistory heapLimit placement key keys left right queries
    count initialTree initialHeap initialEntry)
    (ordered : (initialTree.inorder.map key).Pairwise (· < ·)) : Answers history := by
  have order : ∀ i, i ≤ count → ((history.trees i).inorder.map key).Pairwise (· < ·) := by
    intro i hi
    rwa [history.inorder i hi]
  have memory : ∀ i, i < count → HeapRep placement heapLimit (history.heaps (i + 1))
      (Ram.Source.State.ofRam (history.targets i)) := by
    intro i hi
    rw [← history.resumed i hi]
    exact history.memory _ hi
  refine ⟨history.inorder, order, history.represented, ?_,
    fun i hi => .of_trace (history.trace i hi), memory, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro input i hi
    exact ⟨history.represented i hi, (history.inorder i hi).symm ▸ input.unique,
      input.keysLeft, input.keysRight, input.leftRight⟩
  · intro i hi
    rw [history.returned i hi, valueWords_nat, List.map_singleton]
    exact congrArg (fun n : Nat => [n])
      (Ram.Word.ofNat_toNat_of_lt (root_range (history.represented _ hi) (memory i hi)))
  · intro i hi
    rw [root_eq_getD, root_eq_getD, (history.trace i hi).root_eq]
  · intro i hi
    exact root_zero_iff (history.represented _ hi) (history.inorder _ hi)
  · intro i hi
    rw [← history.inorder i hi.le]
    exact lookup_iff (.of_trace (history.trace i hi)) (history.represented _ hi) (order i hi.le)
  · intro i hi nz
    have read := (memory i hi).read ((history.represented _ hi).read_key (root_mem nz))
    exact (congrArg (fun word : Ram.Word w => word.toNat) read.1).trans
      (cellWord_toNat read.2.2)
  · intro kl kr values observed i hi
    suffices contents : keys.Contents (history.heaps i) values from
      ⟨contents, (history.memory i hi).view_arrayAt contents⟩
    induction i with
    | zero => rwa [history.initial_heap]
    | succ i ih =>
      exact (history.frame i hi).contents (ih (Nat.le_of_succ_le hi)) (fun _ bound =>
        (history.represented i (Nat.le_of_succ_le hi)).key_not_mem_linkCells kl kr bound)

end Complexity.Language.Examples.Splay.Complete
