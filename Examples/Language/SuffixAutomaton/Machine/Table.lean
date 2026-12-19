/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Trace
import Complexity.Language.Heap

/-! # Table observations at each intermediate heap -/

namespace Complexity.Language.Examples.SuffixAutomaton


/-- Bounded data and enough room for the two fresh rows. -/
structure Seen (xs : Buffer .nat) (f : Nat) (a : Table) (h : Heap) : Prop where
  contents : xs.Contents h a
  room : 4*(f+2) ≤ a.size
  small : ∀ k (hk : k < a.size), a[k] < a.size

namespace Seen

variable {xs : Buffer .nat} {f : Nat} {a : Table} {h : Heap}

theorem read (s : Seen xs f a h) (k : Nat) (hk : k < 4*(f+2)) :
    h.read xs k = .ok (a.getD k 0) := by
  have valid := hk.trans_le s.room
  simpa [Array.getD, valid] using s.contents.read valid

theorem bounded (s : Seen xs f a h) (k : Nat) : a.getD k 0 < a.size := by
  have := s.room
  by_cases valid : k < a.size
  · simpa [Array.getD, valid] using s.small k valid
  · simp [Array.getD, valid]; omega

theorem store (s : Seen xs f a h) (k v : Nat) (hk : k < 4*(f+2)) (hv : v < a.size) :
    ∃ h', h.write xs k v = .ok h' ∧ Seen xs f (put a k v) h' := by
  have valid := hk.trans_le s.room
  obtain ⟨h', written, obs⟩ := s.contents.write_exists valid v
  refine ⟨h', written, ?_⟩
  simp only [put, Array.setIfInBounds_def, dif_pos valid]
  refine ⟨obs, by simpa using s.room, ?_⟩
  intro j hj
  rw [Array.getElem_set]
  split
  · simpa using hv
  · simpa using s.small j (by simpa using hj)

theorem copy (s : Seen xs f a h) {p q : Nat} (hq : q < f)
    (grow : len a p + 1 < a.size) :
    ∃ h₁, h.write xs (4*(f+1)) (len a p+1) = .ok h₁ ∧
    ∃ h₂, h₁.write xs (4*(f+1)+1) (link a q) = .ok h₂ ∧
    ∃ h₃, h₂.write xs (4*(f+1)+2) (arc a q 0) = .ok h₃ ∧
    ∃ h₄, h₃.write xs (4*(f+1)+3) (arc a q 1) = .ok h₄ ∧
    ∃ h₅, h₄.write xs (4*q+1) (f+1) = .ok h₅ ∧
    ∃ h₆, h₅.write xs (4*f+1) (f+1) = .ok h₆ ∧ Seen xs f (clone a f p q) h₆ := by
  have room := s.room
  obtain ⟨_, w₁, s₁⟩ := s.store (4*(f+1)) _ (by omega) grow
  obtain ⟨_, w₂, s₂⟩ := s₁.store (4*(f+1)+1) (link a q) (by omega)
    (by simpa [put, link] using s.bounded (4*q+1))
  obtain ⟨_, w₃, s₃⟩ := s₂.store (4*(f+1)+2) (arc a q 0) (by omega)
    (by simpa [put, arc] using s.bounded (4*q+2))
  obtain ⟨_, w₄, s₄⟩ := s₃.store (4*(f+1)+3) (arc a q 1) (by omega)
    (by simpa [put, arc] using s.bounded (4*q+3))
  obtain ⟨_, w₅, s₅⟩ := s₄.store (4*q+1) (f+1) (by omega) (by simp [put]; omega)
  obtain ⟨_, w₆, s₆⟩ := s₅.store (4*f+1) (f+1) (by omega) (by simp [put]; omega)
  exact ⟨_, w₁, _, w₂, _, w₃, _, w₄, _, w₅, _, w₆, s₆⟩

end Seen

end Complexity.Language.Examples.SuffixAutomaton
