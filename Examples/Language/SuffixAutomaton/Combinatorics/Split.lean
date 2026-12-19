/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Amortized

/-! # A clone separates two representatives of the original target -/

namespace Complexity.Language.Examples.SuffixAutomaton.Endpos

open scoped Classical

private theorem prefix_compare {x y w : Word} (hx : x <+: w) (hy : y <+: w)
    (le : x.length ≤ y.length) : x <+: y := by
  have eq : x = y.take x.length := by
    conv => rhs; rw [List.prefix_iff_eq_take.mp hy, List.take_take, min_eq_left le]
    exact List.prefix_iff_eq_take.mp hx
  exact List.prefix_iff_eq_take.mpr eq

private theorem length_le {w u : Word} {s : State} (h : ends w u = s) (ne : s ≠ ∅) :
    u.length ≤ w.length := by
  obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr ne
  rw [← h] at hd
  have le := (show u <+: w.drop d from hd).length_le
  rw [List.length_drop] at le
  omega

theorem maxLen_attained {w u : Word} {s : State} (h : ends w u = s) (ne : s ≠ ∅) :
    ∃ v : Word, v.length = maxLen w s ∧ ends w v = s := by
  unfold maxLen
  exact Nat.findGreatest_spec (P := fun k => ∃ v : Word, v.length = k ∧ ends w v = s)
    (length_le h ne) ⟨u, rfl, h⟩

theorem le_maxLen {w u : Word} {s : State} (h : ends w u = s) (ne : s ≠ ∅) :
    u.length ≤ maxLen w s :=
  Nat.le_findGreatest (P := fun k => ∃ v : Word, v.length = k ∧ ends w v = s)
    (length_le h ne) ⟨u, rfl, h⟩

/-- At the first hit, extending a longest source representative gives
the longest suffix in the old target class. -/
theorem first_hit {w : Word} {c : Bool} {p : State} {a ps : List State}
    (path : chain w = a ++ p :: ps) (miss : ∀ t ∈ a, edge w c t = ∅)
    (hit : edge w c p ≠ ∅) :
    ∃ x : Word, x.length = maxLen w p + 1 ∧ ends w x = edge w c p ∧
      ∀ y : Word, ends w y = edge w c p → (y <+: c :: w ↔ y.length ≤ x.length) := by
  have hp : p ∈ chain w := by simp [path]
  have pne : p ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem hp⟩
  obtain ⟨u, _, hu⟩ := mem_chain.mp hp
  obtain ⟨v, hv, ev⟩ := maxLen_attained hu pne
  have vp : v <+: w := by
    have h := zero_mem hp
    rw [← ev] at h
    simpa [ends] using h
  have ex : ends w (c :: v) = edge w c p := by rw [← edge_ends, ev]
  refine ⟨c :: v, by simp [hv], ex, ?_⟩
  intro y ey
  constructor
  · intro hy
    cases y with
    | nil => simp
    | cons b z =>
      obtain ⟨rfl, hz⟩ := List.cons_prefix_cons.mp hy
      have mem : ends w z ∈ chain w := mem_chain.mpr ⟨z, hz, rfl⟩
      have incl : p ⊆ ends w z := by
        rw [path, List.mem_append, List.mem_cons] at mem
        rcases mem with before | eq | after
        · have bad := miss _ before
          rw [edge_ends, ey] at bad
          exact (hit bad).elim
        · rw [eq]
        · have order := chain_ordered w
          rw [path, List.pairwise_append, List.pairwise_cons] at order
          exact order.2.1.1 _ after
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      by_contra! longer
      have vpre := prefix_compare vp hz longer.le
      have ez : ends w z = p := by
        apply Set.Subset.antisymm _ incl
        rw [← ev]
        exact fun ⦃_⦄ h => vpre.trans h
      have := le_maxLen ez pne
      omega
  · intro le
    obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr hit
    have hy : y <+: w.drop d := show d ∈ ends w y from ey.symm ▸ hd
    have hx : c :: v <+: w.drop d := show d ∈ ends w (c :: v) from ex.symm ▸ hd
    exact (prefix_compare hy hx le).trans (List.prefix_cons_inj c |>.mpr vp)

/-- A real split, with short and long representatives previously in the
same state. Only the short one gains the new endpoint. -/
theorem clone_split {w : Word} {c : Bool} {p : State} {a ps : List State}
    (path : chain w = a ++ p :: ps) (miss : ∀ t ∈ a, edge w c t = ∅)
    (hit : edge w c p ≠ ∅) (split : maxLen w p + 1 ≠ maxLen w (edge w c p)) :
    ∃ x y : Word, x.length = maxLen w p + 1 ∧ y.length = maxLen w (edge w c p) ∧
      x.length < y.length ∧ ends w x = edge w c p ∧ ends w y = edge w c p ∧
      0 ∈ ends (c :: w) x ∧ 0 ∉ ends (c :: w) y := by
  obtain ⟨x, hx, ex, iff⟩ := first_hit path miss hit
  obtain ⟨y, hy, ey⟩ := maxLen_attained ex hit
  have le := le_maxLen ex hit
  refine ⟨x, y, hx, hy, by omega, ex, ey, ?_, ?_⟩
  · simpa [ends] using (iff x ex).mpr le_rfl
  · simpa [ends] using mt (iff y ey).mp (by omega)

/-- Specialize the split to the result of the mathematical first walk.
The second walk necessarily redirects at least its first row. -/
theorem scanned_split {w : Word} {c : Bool} {p : State} {ps : List State}
    (rest : (scan w c ∅ (chain w)).2 = p :: ps)
    (split : maxLen w p + 1 ≠ maxLen w (edge w c p)) :
    0 < (updates w c).2 ∧
    ∃ x y : Word, ends w x = ends w y ∧ ends (c :: w) x ≠ ends (c :: w) y := by
  obtain ⟨path, miss, stop⟩ := scan_spec w c ∅ (chain w)
  rw [rest] at path
  obtain ⟨x, y, _, _, _, ex, ey, hx, hy⟩ := clone_split path miss (stop p ps rest) split
  refine ⟨?_, x, y, ex.trans ey.symm, fun eq => hy (eq ▸ hx)⟩
  simp only [updates, rest, redirects, if_neg split]
  rw [scan, if_pos rfl]
  exact Nat.zero_lt_succ _

end Complexity.Language.Examples.SuffixAutomaton.Endpos
