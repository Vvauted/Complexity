/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Complete.Result

/-!
# Concrete observations of splay calls

Each check specializes the ordinary tree theorem and keeps a single compiled
history. Query positions are zero based. A miss can return a different key.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

private def Observed (t : Tree Nat) (qs : List Nat) (post : (Nat → Option Nat) → Prop) : Prop :=
  ∃ (initial : Tree Nat) (key : Nat → Nat) (w : Nat) (keys left right : Buffer .nat)
      (h : Heap) (limit : Nat) (placement : Nat → Ram.Word w) (entry : Ram.Source.State w)
      (history : SplayRunHistory limit placement key keys left right
        (fun i => qs[i]?.getD 0) qs.length initial h entry),
    initial.map key = t ∧ Answers history ∧
    post (fun i => returnedKey placement keys (history.targets i))

private theorem observe (t : Tree Nat) (qs : List Nat) (ordered : t.inorder.Pairwise (· < ·))
    (post : (Nat → Option Nat) → Prop)
    (check : ∀ result : Nat → Option Nat,
      (∀ i, i < qs.length → (result i = some (qs[i]?.getD 0) ↔ qs[i]?.getD 0 ∈ t.inorder)) →
      (∀ i, i < qs.length → t = .nil → result i = none) → post result) :
    Observed t qs post := by
  obtain ⟨initial, key, width, _, _, _, _, shape, _, launch⟩ := splay_tree t qs ordered
  obtain ⟨keys, left, right, h, limit, placement, entry, history, _, _, _, _, _, _, _, a,
    _, hits, _⟩ := launch width le_rfl
  refine ⟨initial, key, width, keys, left, right, h, limit, placement, entry, history,
    shape, a, check _ hits ?_⟩
  intro i hi empty
  have nil : initial = .nil := by
    have e := shape.trans empty
    cases initial with
    | nil => rfl
    | node => simp [Tree.map] at e
  unfold returnedKey
  rw [a.returned i hi, (a.empty i hi).mpr nil]
  rfl

-- An initialized tree needs no invocation or touched address for an empty batch.
example :
    ∃ (initial : Tree Nat) (key : Nat → Nat) (w : Nat) (keys left right : Buffer .nat)
        (h : Heap) (limit : Nat) (placement : Nat → Ram.Word w) (entry : Ram.Source.State w)
        (history : SplayRunHistory limit placement key keys left right
          (fun i => ([] : List Nat)[i]?.getD 0) 0 initial h entry),
      initial.map key = .node 0 .nil .nil ∧ Input key keys left right initial h ∧
      accesses history = ∅ := by
  obtain ⟨initial, key, width, _, _, _, _, shape, _, launch⟩ :=
    splay_tree (.node 0 .nil .nil) [] (by decide)
  obtain ⟨keys, left, right, h, limit, placement, entry, history, input, _⟩ := launch width le_rfl
  exact ⟨initial, key, width, keys, left, right, h, limit, placement, entry, history,
    shape, input, by simp [accesses]⟩

-- A query for zero on the empty tree returns no key.
example : Observed .nil [0] (fun result => result 0 = none) := by
  refine observe _ _ ?_ _ ?_
  · decide
  exact fun _ _ empty => empty 0 (by decide) rfl

-- Zero is a real key on this tree, including after a repeated request.
example : Observed (.node 0 .nil .nil) [0, 0]
    (fun result => result 0 = some 0 ∧ result 1 = some 0) := by
  refine observe _ _ ?_ _ ?_
  · decide
  intro result hits _
  exact ⟨(hits 0 (by decide)).mpr (by decide), (hits 1 (by decide)).mpr (by decide)⟩

-- Cross the two branches, miss between keys, then return to the first key.
example : Observed (.node 4 (.node 2 .nil .nil) (.node 6 .nil .nil)) [6, 2, 3, 6]
    (fun result => result 0 = some 6 ∧ result 1 = some 2 ∧
      result 2 ≠ some 3 ∧ result 3 = some 6) := by
  refine observe _ _ ?_ _ ?_
  · decide
  intro result hits _
  exact ⟨(hits 0 (by decide)).mpr (by decide), (hits 1 (by decide)).mpr (by decide),
    fun eq => (by decide : 3 ∉ ([2, 4, 6] : List Nat)) ((hits 2 (by decide)).mp eq),
    (hits 3 (by decide)).mpr (by decide)⟩

end Complexity.Language.Examples.Splay.Complete
