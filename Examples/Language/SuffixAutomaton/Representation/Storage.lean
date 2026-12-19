/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Trace

/-! # Unused storage and width across actual suffix-automaton writes -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

/-- Physical layout invariant. All unused cells are zero, including those
beyond the next pair of rows. No spare capacity is needed at termination. -/
structure Storage (a : Table) (f n : Nat) : Prop where
  size : a.size = 4*(2*n+2)
  spare : ∀ k, 4*f ≤ k → k < a.size → a.getD k 0 = 0
  small : ∀ k (hk : k < a.size), a[k] < a.size

variable {a out : Table} {last f n next i r b p q : Nat}

theorem Storage.width (h : Storage a f n) {bits : Nat} (fit : 32*n+36 < 2^bits) :
    4*a.size+4 < 2^bits := by rw [h.size]; omega

theorem Storage.bound (h : Storage a f n) (k : Nat) : a.getD k 0 < a.size := by
  have := h.size
  by_cases hk : k < a.size
  · simpa [Array.getD, hk] using h.small k hk
  · simp [Array.getD, hk]; omega

private theorem Storage.later (h : Storage a f n) (le : f ≤ next) : Storage a next n :=
  ⟨h.size, fun k hk => h.spare k (by omega), h.small⟩

private theorem Storage.write (h : Storage a next n) {j v : Nat}
    (hj : j < 4*next) (hv : v < 4*(2*n+2)) : Storage (put a j v) next n := by
  by_cases valid : j < a.size
  · simp only [put, Array.setIfInBounds_def, dif_pos valid]
    refine ⟨by simpa using h.size, ?_, ?_⟩
    · intro k lo hi
      have hk : k < a.size := by simpa using hi
      have zero := h.spare k lo hk
      simp only [Array.getD, Array.size_set, dif_pos hk] at zero ⊢
      change (a.set j v)[k]'hi = 0
      rw [Array.getElem_set]
      split
      · omega
      · exact zero
    · intro k hk
      rw [Array.getElem_set]
      split
      · simpa [h.size] using hv
      · simpa using h.small k (by simpa using hk)
  · simpa [put, Array.setIfInBounds_def, valid] using h

private theorem after_split (w : Walk f b out next a p q i r) (pos : 0 < q) :
    next = f+2 := by
  induction w <;> omega

private theorem walk_storage (w : Walk f b out next a p q i r) (hb : b < 2)
    (cap : 4*(f+2) ≤ 4*(2*n+2)) (h : Storage a next n) : Storage out next n := by
  induction w with
  | root eq hn | direct _ _ _ _ _ _ eq hn =>
    rw [eq]
    exact h.write (by omega) (by omega)
  | install _ _ _ walk ih | redirect _ _ _ _ _ walk ih =>
    have := walk.next_id
    exact ih (h.write (by omega) (by omega))
  | @split t s d _ _ _ _ pos hi _ room walk ih =>
    have hn := after_split walk pos
    have l := h.bound (4*d+1)
    have z := h.bound (4*d+2)
    have o := h.bound (4*d+3)
    rw [h.size] at l z o room
    apply ih
    unfold clone
    dsimp only
    apply Storage.write _ (by omega) (by omega)
    apply Storage.write _ (by omega) (by omega)
    apply Storage.write _ (by omega) o
    apply Storage.write _ (by omega) z
    apply Storage.write _ (by omega) l
    exact h.write (by omega) room
  | done _ _ _ _ eq _ => exact eq.symm ▸ h

/-- An invocation may consume one row or both. In the former case the
second spare row is still zero and usable by the following invocation. -/
theorem Storage.after (h : Storage a f n) (e : Extension a last f b out next i r) :
    Storage out next n := by
  have cap := e.capacity
  have grow := e.growth
  rw [h.size] at cap grow
  have := e.walk.next_id
  exact walk_storage e.walk e.binary cap ((h.later (by omega)).write (by omega) grow)

end Complexity.Language.Examples.SuffixAutomaton.Bridge
