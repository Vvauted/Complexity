/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Combinatorics.Split

/-! # Numbering every factor class under online extension -/

namespace Complexity.Language.Examples.SuffixAutomaton.Endpos

open scoped Classical

/-- Class zero collects all non-factors. The bound is the first unused row. -/
structure Index (w : Word) (f : Nat) (num : Word → Nat) : Prop where
  zero : ∀ u, num u = 0 ↔ ends w u = ∅
  same : ∀ u v, num u = num v ↔ ends w u = ends w v
  bound : ∀ u, num u < f
  root : num [] = 1

/-- A genuine split has both a gaining and a non-gaining representative. -/
def Divides (w : Word) (c : Bool) (s : State) : Prop :=
  s ≠ ∅ ∧ ∃ x y : Word, ends w x = s ∧ ends w y = s ∧
    x <+: c :: w ∧ ¬ y <+: c :: w

variable {w u v x y : Word} {c : Bool} {s t : State}
  {f : Nat} {num : Word → Nat}

theorem refine_ends : ends (c :: w) u = ends (c :: w) v ↔
    ends w u = ends w v ∧ (u <+: c :: w ↔ v <+: c :: w) := by
  constructor
  · intro eq
    constructor
    · ext d
      have e : d+1 ∈ ends (c :: w) u ↔ d+1 ∈ ends (c :: w) v := by rw [eq]
      simpa [ends] using e
    · have e : 0 ∈ ends (c :: w) u ↔ 0 ∈ ends (c :: w) v := by rw [eq]
      simpa [ends] using e
  · rintro ⟨old, gain⟩
    ext d
    cases d with
    | zero => simpa [ends] using gain
    | succ d =>
      have e : d ∈ ends w u ↔ d ∈ ends w v := by rw [old]
      simpa [ends] using e

theorem absent : ends (c :: w) u = ∅ ↔ ends w u = ∅ ∧ ¬ u <+: c :: w := by
  simp only [Set.eq_empty_iff_forall_notMem]
  constructor
  · exact fun h => ⟨fun d => by simpa [ends] using h (d+1), by simpa [ends] using h 0⟩
  · rintro ⟨old, gain⟩ (_ | d)
    · simpa [ends] using gain
    · simpa [ends] using old d

theorem prefix_shorter {z : Word} (hx : x <+: z) (hy : y <+: z)
    (le : x.length ≤ y.length) : x <+: y := by
  apply List.prefix_iff_eq_take.mpr
  conv => rhs; rw [List.prefix_iff_eq_take.mp hy, List.take_take, min_eq_left le]
  exact List.prefix_iff_eq_take.mp hx

theorem ends_anti (w : Word) (h : u <+: v) : ends w v ⊆ ends w u :=
  fun ⦃_⦄ hd => h.trans hd

/-- No longer gaining factor can escape a split class. -/
theorem trapped (old : ends w x = ends w u)
    (gain : x <+: c :: w) (lost : ¬ u <+: c :: w)
    (hy : y <+: c :: w) (le : x.length ≤ y.length) (present : ends w y ≠ ∅) :
    ends w x = ends w y := by
  have xy := prefix_shorter gain hy le
  obtain ⟨d, dy⟩ := Set.nonempty_iff_ne_empty.mpr present
  have dx := ends_anti w xy dy
  have du : u <+: w.drop d := show d ∈ ends w u from old ▸ dx
  have yu : y <+: u := by
    rcases le_total y.length u.length with h | h
    · exact prefix_shorter dy du h
    · exact (lost ((prefix_shorter du dy h).trans hy)).elim
  exact Set.Subset.antisymm (old.symm ▸ ends_anti w yu) (ends_anti w xy)

theorem Divides.unique (hs : Divides w c s) (ht : Divides w c t) : s = t := by
  obtain ⟨sn, a, b, ea, eb, ha, hb⟩ := hs
  obtain ⟨tn, d, e, ed, ee, hd, he⟩ := ht
  subst s t
  rcases le_total a.length d.length with h | h
  · exact trapped eb.symm ha hb hd h tn
  · exact (trapped ee.symm hd he ha h sn).symm

noncomputable def advance (w : Word) (c : Bool) (f : Nat) (num : Word → Nat)
    (u : Word) : Nat :=
  if u <+: c :: w then
    if num u = 0 then f else if Divides w c (ends w u) then f+1 else num u
  else num u

noncomputable def limit (w : Word) (c : Bool) (f : Nat) : Nat :=
  if ∃ s, Divides w c s then f+2 else f+1

theorem Index.room (h : Index w f num) : 1 < f := h.root ▸ h.bound []

theorem Index.advance_zero (h : Index w f num) (c : Bool) (u : Word) :
    advance w c f num u = 0 ↔ ends (c :: w) u = ∅ := by
  rw [absent, ← h.zero]
  have := h.room
  unfold advance
  by_cases hu : u <+: c :: w
  · rw [if_pos hu]
    constructor
    · intro hz; split_ifs at hz <;> omega
    · exact fun e => (e.2 hu).elim
  · simp [hu]

private theorem same_gain (h : Index w f num) (hu : u <+: c :: w)
    (hv : ¬ v <+: c :: w) : advance w c f num u ≠ advance w c f num v := by
  have hvf := h.bound v
  simp only [advance, if_pos hu, if_neg hv]
  split
  · omega
  split
  · omega
  · rename_i hn no
    intro eq
    exact no ⟨mt (h.zero u).mpr hn, u, v, rfl, (h.same u v).mp eq |>.symm, hu, hv⟩

theorem Index.advance_same (h : Index w f num) (c : Bool) (u v : Word) :
    advance w c f num u = advance w c f num v ↔ ends (c :: w) u = ends (c :: w) v := by
  rw [refine_ends]
  by_cases hu : u <+: c :: w <;> by_cases hv : v <+: c :: w
  · simp only [hu, hv, iff_self, and_true]
    constructor
    · have uf := h.bound u
      have vf := h.bound v
      simp only [advance, if_pos hu, if_pos hv]
      split_ifs
      all_goals first
        | exact fun _ => Divides.unique (by assumption) (by assumption)
        | exact fun e => (h.same u v).mp (by omega)
    · intro e
      simp only [advance, if_pos hu, if_pos hv, e, (h.same u v).mpr e]
  · simp [hu, hv, same_gain h hu hv]
  · simp [hu, hv, Ne.symm (same_gain h hv hu)]
  · simp [advance, hu, hv, h.same]

theorem Index.step (h : Index w f num) (c : Bool) :
    Index (c :: w) (limit w c f) (advance w c f num) := by
  refine ⟨h.advance_zero c, h.advance_same c, ?_, ?_⟩
  · intro u
    have := h.bound u
    unfold advance limit
    split_ifs <;> first | omega | exact False.elim (by solve | exact (by assumption : ¬ ∃ s, Divides w c s) ⟨_, by assumption⟩)
  · have no : ¬ Divides w c (ends w []) := by
      rintro ⟨_, _, y, _, ey, _, hy⟩
      have last : w.length ∈ ends w y := by rw [ey]; simp [ends]
      have empty : y = [] := by simpa [ends] using last
      simp [empty] at hy
    simp [advance, no, h.root]

/-- Empty automaton with root 1 and first free row 2. -/
def seed (u : Word) : Nat := if u = [] then 1 else 0

theorem start : Index [] 2 seed := by
  have z : ∀ u, seed u = 0 ↔ ends [] u = ∅ := by
    intro u
    simp [seed, Set.eq_empty_iff_forall_notMem, ends]
  refine ⟨z, ?_, ?_, rfl⟩
  · intro u v
    by_cases e : u = [] <;> by_cases d : v = []
    · simp [e, d]
    · rw [(z v).mp (by simp [seed, d]), ← z]; simp [seed, d]
    · rw [(z u).mp (by simp [seed, e]), eq_comm (a := (∅ : State)), ← z]; simp [seed, e]
    · rw [(z v).mp (by simp [seed, d]), ← z]; simp [seed, d]
  · intro u; unfold seed; split <;> decide

theorem whole_fresh (w : Word) (c : Bool) : ends w (c :: w) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  have le := (show c :: w <+: w.drop d from hd).length_le
  simp only [List.length_cons, List.length_drop] at le
  omega

theorem Index.fresh (h : Index w f num) (c : Bool) :
    advance w c f num (c :: w) = f := by
  simp [advance, (h.zero _).mpr (whole_fresh w c)]

/-- The unique split class and the code's length test agree. -/
theorem divides_iff {p : State} {a ps : List State}
    (path : chain w = a ++ p :: ps) (miss : ∀ t ∈ a, edge w c t = ∅)
    (hit : edge w c p ≠ ∅) :
    Divides w c (edge w c p) ↔ maxLen w p + 1 ≠ maxLen w (edge w c p) := by
  obtain ⟨x, hx, ex, cut⟩ := first_hit path miss hit
  constructor
  · rintro ⟨_, _, y, _, ey, _, ny⟩ eq
    exact ny ((cut y ey).mpr ((le_maxLen ey hit).trans (by omega)))
  · intro ne
    obtain ⟨y, hy, ey⟩ := maxLen_attained ex hit
    have le := le_maxLen ex hit
    exact ⟨hit, x, y, ex, ey, (cut x ex).mpr le_rfl, mt (cut y ey).mp (by omega)⟩

end Complexity.Language.Examples.SuffixAutomaton.Endpos
