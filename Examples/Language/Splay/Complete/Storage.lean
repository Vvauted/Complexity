/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Sequence
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedBases
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedInput

/-!
# Preparing the three splay columns

Dense positive identifiers index three distinct registered objects. Each includes
a slot at zero, even for the empty tree. Host preparation is outside the calls.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler
open Complexity.Program (RamInput)

/-- Child identifiers at a row of the initial tree. -/
private def links : Tree Nat → Nat → Nat × Nat
  | .nil, _ => (0, 0)
  | .node x a b, i =>
    if i = x then (root a, root b) else if i ∈ a.inorder then links a i else links b i

private abbrev Columns := Array Nat × Array Nat × Array Nat

private def column (n : Nat) (f : Nat → Nat) : Array Nat :=
  Array.ofFn fun i : Fin n => f i.val

private def data (t : Tree Nat) (key : Nat → Nat) : Columns :=
  let n := t.numNodes + 1
  (column n key, column n (fun i => (links t i).1), column n (fun i => (links t i).2))

private theorem readColumn {n i : Nat} {f : Nat → Nat} {buf : Buffer .nat} {h : Heap}
    (obs : buf.Contents h (column n f)) (hi : i < n) :
    h.read buf i = .ok (f i) := by
  simpa only [column, Array.getElem_ofFn] using
    obs.read (index := i) (by simpa only [column, Array.size_ofFn] using hi)

/-- Restrict the same three observations to each child without repacking. -/
private theorem buildRep {key : Nat → Nat} {keys left right : Buffer .nat} {h : Heap}
    (t : Tree Nat) (unique : t.inorder.Nodup)
    (rows : ∀ i ∈ t.inorder, 0 < i ∧ h.read keys i = .ok (key i) ∧
      h.read left i = .ok (links t i).1 ∧ h.read right i = .ok (links t i).2) :
    Rep key keys left right h t := by
  induction t with
  | nil => exact .nil
  | node x a b ha hb =>
    obtain ⟨pos, k, l, r⟩ := rows x (by simp)
    simp only [links] at l r
    refine .node pos.ne' k l r (ha (Tree.nodup_inorder_left unique) ?_)
      (hb (Tree.nodup_inorder_right unique) ?_)
    · intro i hi
      have ne : i ≠ x := fun eq => Tree.root_not_mem_inorder_left unique (eq ▸ hi)
      simpa only [links, if_neg ne, if_pos hi] using rows i (Tree.inorder_left_subset x a b hi)
    · intro i hi
      have ne : i ≠ x := fun eq => Tree.root_not_mem_inorder_right unique (eq ▸ hi)
      have absent : i ∉ a.inorder := fun mem => Tree.disjoint_inorder_children unique mem hi
      simpa only [links, if_neg ne, if_neg absent] using rows i (Tree.inorder_right_subset x a b hi)

private def reserve (t : Tree Nat) := 3 * (t.numNodes + 1) + 1

private theorem cursor (t : Tree Nat) (key : Nat → Nat) :
    RamInput.cursor (data t key) = reserve t := by
  let a := data t key
  change a.2.2.size + 1 + a.2.1.size + a.1.size = _
  simp only [a, data, column, Array.size_ofFn, reserve]
  omega

private def largest (t : Tree Nat) (qs : List Nat) :=
  max (lowerCode Implementation.program Implementation.splayId).length
    (max (splaySequenceCapacity (reserve t) t.numNodes) (qs.foldr max 0))

/-- A concrete width covering the input words, code, call stack and all queries. -/
def sufficient (initial : Tree Nat) (key : Nat → Nat) (qs : List Nat) : Nat :=
  max (1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth (RamInput.words (data initial key)))
    (Nat.log2 (largest initial qs) + 1)

private theorem query_le (qs : List Nat) (i : Nat) (hi : i < qs.length) :
    qs[i]?.getD 0 ≤ qs.foldr max 0 := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact le_max_left x _
    | succ i => exact (ih i (Nat.lt_of_succ_lt_succ hi)).trans (le_max_right x _)

/-- Materialize the initial source and RAM states for every sufficiently wide
machine. The heap reservation is independent of the number of requests. -/
theorem prepared (initial : Tree Nat) (key : Nat → Nat) (qs : List Nat) {w : Nat}
    (unique : initial.inorder.Nodup)
    (dense : ∀ id ∈ initial.inorder, 0 < id ∧ id ≤ initial.numNodes)
    (wide : sufficient initial key qs ≤ w) :
    ∃ (keys left right : Buffer .nat) (h : Heap) (heapLimit : Nat)
        (placement : Nat → Ram.Word w) (entry : Ram.Source.State w),
      Input key keys left right initial h ∧ HeapRep placement heapLimit h entry ∧
      keys.length = initial.numNodes + 1 ∧ left.length = initial.numNodes + 1 ∧
      right.length = initial.numNodes + 1 ∧
      FunctionCapacity Implementation.program Implementation.splayId w
        (initial.numNodes / 2) heapLimit ∧
      keys.length < 2 ^ w ∧ left.length < 2 ^ w ∧ right.length < 2 ^ w ∧
      (∀ i, i < qs.length → qs[i]?.getD 0 < 2 ^ w) ∧
      heapLimit ≤ 4 * (initial.numNodes + 1) := by
  let a := data initial key
  let args := Complexity.Program.Input.args a
  let keys : Buffer .nat := args.head
  let left : Buffer .nat := args.tail.head
  let right : Buffer .nat := args.tail.tail.head
  let h := Complexity.Program.Input.heap a
  have contents : keys.Contents h a.1 ∧ left.Contents h a.2.1 ∧ right.Contents h a.2.2 :=
    Complexity.Program.Input.represented a
  have rep : Rep key keys left right h initial := by
    apply buildRep initial unique
    intro i mem
    obtain ⟨pos, bound⟩ := dense i mem
    have hi := Nat.lt_succ_of_le bound
    exact ⟨pos, readColumn (f := key) contents.1 hi,
      readColumn (f := fun j => (links initial j).1) contents.2.1 hi,
      readColumn (f := fun j => (links initial j).2) contents.2.2 hi⟩
  have input : Input key keys left right initial h :=
    ⟨rep, unique, Or.inl (show (2 : Nat) ≠ 1 by decide),
      Or.inl (show (2 : Nat) ≠ 0 by decide), Or.inl (show (1 : Nat) ≠ 0 by decide)⟩
  have lengths : keys.length = initial.numNodes + 1 ∧ left.length = initial.numNodes + 1 ∧
      right.length = initial.numNodes + 1 := by
    change a.1.size = _ ∧ a.2.1.size = _ ∧ a.2.2.size = _
    simp [a, data, column]
  obtain ⟨base, bits⟩ := max_le_iff.mp wide
  have fits : largest initial qs < 2 ^ w :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) bits)
  rw [largest, max_lt_iff, max_lt_iff] at fits
  obtain ⟨code, stack, small⟩ := fits
  have capacity : FunctionCapacity Implementation.program Implementation.splayId w
      (initial.numNodes / 2) (reserve initial) := ⟨by omega, code, stack⟩
  have arena : ArenaRep (RamInput.placement a w) (reserve initial) (reserve initial)
      h (RamInput.entry a w) := by
    rw [← cursor initial key]
    exact (RamInput.arena a w base).at_cursor fun found _ =>
      Complexity.Program.ReservedBases.base a w found
  have room := arena.limit_lt
  unfold reserve at room
  refine ⟨keys, left, right, h, reserve initial, RamInput.placement a w, RamInput.entry a w,
    input, arena.heapRep, lengths.1, lengths.2.1, lengths.2.2, capacity,
    by omega, by omega, by omega, fun i hi => (query_le qs i hi).trans_lt small, ?_⟩
  unfold reserve
  omega

end Complexity.Language.Examples.Splay.Complete
