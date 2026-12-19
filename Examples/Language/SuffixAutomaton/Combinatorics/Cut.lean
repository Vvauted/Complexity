/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Combinatorics.Index

/-! # Longest old factor at the new endpoint -/

namespace Complexity.Language.Examples.SuffixAutomaton.Endpos

open scoped Classical

/-- The first successful lookup, with the empty suffix on exhaustion. -/
structure Cut (w : Word) (c : Bool) (x : Word) : Prop where
  gain : x <+: c :: w
  old : ends w x ≠ ∅
  longest : ∀ u : Word, u <+: c :: w → ends w u ≠ ∅ → u.length ≤ x.length

variable {w u v x : Word} {c : Bool} {s : State} {num : Word → Nat} {f : Nat}

theorem suffix_mem (h : u <+: w) : ends w u ∈ chain w :=
  mem_chain.mpr ⟨u, h, rfl⟩

theorem Cut.exhausted (miss : ∀ t ∈ chain w, edge w c t = ∅) : Cut w c [] := by
  refine ⟨by simp, Set.nonempty_iff_ne_empty.mp ⟨0, by simp [ends]⟩, ?_⟩
  rintro (_ | ⟨b,u⟩) hu ne
  · exact le_rfl
  · obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp hu
    rw [← edge_ends, miss _ (suffix_mem hp)] at ne
    contradiction

theorem Cut.hit {p : State} {a ps : List State} (path : chain w = a ++ p :: ps)
    (miss : ∀ t ∈ a, edge w c t = ∅) (hit : edge w c p ≠ ∅) :
    ∃ x, Cut w c x ∧ x.length = maxLen w p + 1 ∧ ends w x = edge w c p := by
  obtain ⟨x, hx, ex, cut⟩ := first_hit path miss hit
  refine ⟨x, ⟨(cut x ex).mpr le_rfl, ex.symm ▸ hit, ?_⟩, hx, ex⟩
  rintro (_ | ⟨b,u⟩) hu ne
  · exact Nat.zero_le _
  obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp hu
  have mem := suffix_mem hp
  rw [path, List.mem_append, List.mem_cons] at mem
  have sub : p ⊆ ends w u := by
    rcases mem with before | eq | after
    · rw [← edge_ends, miss _ before] at ne
      contradiction
    · rw [eq]
    · have order := chain_ordered w
      rw [path, List.pairwise_append, List.pairwise_cons] at order
      exact order.2.1.1 _ after
  have pm : p ∈ chain w := by simp [path]
  obtain ⟨v, _, ev⟩ := mem_chain.mp pm
  obtain ⟨y, hy, ey⟩ := maxLen_attained ev (Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem pm⟩)
  have yp : y <+: w := by
    have h := zero_mem pm
    rw [← ey] at h
    simpa [ends] using h
  by_contra! bad
  simp only [List.length_cons] at bad
  have eq : ends w u = p :=
    Set.Subset.antisymm (by rw [← ey]; exact ends_anti w (prefix_shorter yp hp (by omega))) sub
  have := le_maxLen eq (Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem pm⟩)
  omega

theorem Cut.only (h : Cut w c x) (d : Divides w c s) : s = ends w x := by
  obtain ⟨ne, u, v, eu, ev, hu, hv⟩ := d
  subst s
  exact trapped ev.symm hu hv h.gain (h.longest u hu ne) h.old

theorem Cut.boundary {b : Bool} (h : Cut w c x) (hx : u <+: c :: w)
    (old : ends w u ≠ ∅) (long : ends w (u ++ [b]) = ∅)
    (more : u ++ [b] <+: c :: w) : u = x := by
  have le := h.longest u hx old
  have eq : u.length = x.length := by
    by_contra bad
    have sub := ends_anti w (prefix_shorter more h.gain (by simp; omega))
    exact h.old (Set.eq_empty_of_subset_empty (long ▸ sub))
  exact (prefix_shorter hx h.gain le).eq_of_length eq

theorem Cut.split_length (h : Cut w c x) :
    Divides w c (ends w x) ↔ x.length ≠ maxLen w (ends w x) := by
  constructor
  · rintro ⟨_, _, y, _, ey, _, ny⟩ e
    have le := le_maxLen ey h.old
    obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr h.old
    have dy : y <+: w.drop d := show d ∈ ends w y from ey.symm ▸ hd
    exact ny ((prefix_shorter dy hd (by omega)).trans h.gain)
  · intro ne
    obtain ⟨y, hy, ey⟩ := maxLen_attained (u := x) rfl h.old
    have le := le_maxLen (u := x) rfl h.old
    refine ⟨h.old, x, y, rfl, ey, h.gain, fun gain => ?_⟩
    have := h.longest y gain (ey.symm ▸ h.old)
    omega

/-- If two old adjacent representatives differ, the shorter is never
on the gaining side of a split. -/
theorem shorter_stable {b : Bool} (old : ends w (u ++ [b]) ≠ ∅)
    (diff : ends w (u ++ [b]) ≠ ends w u) (gain : u <+: c :: w) :
    ¬ Divides w c (ends w u) := by
  rintro ⟨_, _, y, _, ey, _, ny⟩
  obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr old
  have pre : u <+: u ++ [b] := by simp
  have du := ends_anti w pre hd
  have dy : y <+: w.drop d := show d ∈ ends w y from ey.symm ▸ du
  have len : u.length < y.length := by
    by_contra! le
    exact ny ((prefix_shorter dy du le).trans gain)
  apply diff
  apply Set.Subset.antisymm (ends_anti w pre)
  have sub := ends_anti w (prefix_shorter hd dy (by simp; omega))
  rwa [ey] at sub

end Complexity.Language.Examples.SuffixAutomaton.Endpos
