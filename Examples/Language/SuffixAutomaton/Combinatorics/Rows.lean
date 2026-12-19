/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Combinatorics.Cut

/-! # Global row observations and their evolution through each append -/

namespace Complexity.Language.Examples.SuffixAutomaton.Endpos

open scoped Classical

/-- The three projections needed for a binary row. -/
structure View where
  size : Nat → Nat
  up : Nat → Nat
  go : Nat → Bool → Nat

/-- Links are observed at every change of ID between consecutive suffix
lengths. The property covers all factors, including off-path targets. -/
structure Rows (w : Word) (f : Nat) (num : Word → Nat) (a : View) : Prop extends Index w f num where
  upper : ∀ u, ends w u ≠ ∅ → u.length ≤ a.size (num u)
  attain : ∀ u, ends w u ≠ ∅ → ∃ v : Word, num v = num u ∧ v.length = a.size (num u)
  go : ∀ u, ends w u ≠ ∅ → ∀ b, a.go (num u) b = num (b :: u)
  stop : a.up 1 = 0
  link : ∀ (u : Word) (b : Bool), ends w (u ++ [b]) ≠ ∅ →
    num (u ++ [b]) ≠ num u → a.up (num (u ++ [b])) = num u

/-- Abstract field writes. The clone copies its target *after* installations.
The old-row edge equation is expanded below in terms of suffix membership. -/
structure Writes (w : Word) (c : Bool) (f : Nat) (num : Word → Nat)
    (x : Word) (a t : View) : Prop where
  size : ∀ u, ends w u ≠ ∅ → t.size (num u) = a.size (num u)
  up : ∀ u, ends w u ≠ ∅ → t.up (num u) =
    if Divides w c (ends w u) then f+1 else a.up (num u)
  go : ∀ u, ends w u ≠ ∅ → ∀ b, t.go (num u) b = advance w c f num (b :: u)
  freshSize : t.size f = w.length + 1
  freshUp : t.up f = advance w c f num x
  freshGo : ∀ b, t.go f b = 0
  copy : Divides w c (ends w x) →
    t.size (f+1) = x.length ∧ t.up (f+1) = a.up (num x) ∧
    ∀ b, t.go (f+1) b = t.go (num x) b

variable {w u v x : Word} {c b : Bool} {num : Word → Nat} {f : Nat} {a t : View}

theorem Rows.size_eq (h : Rows w f num a) (old : ends w u ≠ ∅) :
    a.size (num u) = maxLen w (ends w u) := by
  obtain ⟨v, eq, len⟩ := h.attain u old
  obtain ⟨y, hy, ey⟩ := maxLen_attained (u := u) rfl old
  have le := le_maxLen ((h.same _ _).mp eq) old
  have ge := h.upper y (ey.symm ▸ old)
  rw [(h.same _ _).mpr ey] at ge
  omega

theorem Cut.split_eq (cut : Cut w c x) (idx : Index w f num) :
    Divides w c (ends w u) ↔ Divides w c (ends w x) ∧ num u = num x := by
  rw [idx.same]
  exact ⟨fun d => ⟨(cut.only d) ▸ d, cut.only d⟩, fun ⟨d,e⟩ => e.symm ▸ d⟩

/-- The two actual changes to the old column. -/
theorem Rows.edge_update (h : Rows w f num a) (cut : Cut w c x) (old : ends w u ≠ ∅) :
    advance w c f num (b :: u) =
      if b = c ∧ u <+: w then
        if a.go (num u) b = 0 then f
        else if Divides w c (ends w x) ∧ a.go (num u) b = num x then f+1
        else a.go (num u) b
      else a.go (num u) b := by
  simp only [advance, List.cons_prefix_cons, h.go u old,
    cut.split_eq (u := b :: u) h.toIndex]

theorem Index.max_kept (idx : Index w f num) (cut : Cut w c x)
    (old : ends w u ≠ ∅) (len : u.length = maxLen w (ends w u)) :
    advance w c f num u = num u := by
  have nz := mt (idx.zero u).mp old
  by_cases gain : u <+: c :: w
  · have no : ¬ Divides w c (ends w u) := by
      intro d
      have eq := cut.only d
      have le := cut.longest u gain old
      have ge := le_maxLen (u := x) rfl cut.old
      rw [eq] at len
      exact cut.split_length.mp (eq ▸ d) (by omega)
    simp [advance, gain, nz, no]
  · simp [advance, gain]

theorem Index.cut_id (idx : Index w f num) (cut : Cut w c x)
    (d : Divides w c (ends w x)) : advance w c f num x = f+1 := by
  simp [advance, cut.gain, mt (idx.zero x).mp cut.old, d]

theorem gained (ne : ends (c :: w) u ≠ ∅) (empty : ends w u = ∅) : u <+: c :: w :=
  Classical.byContradiction fun bad => ne (absent.mpr ⟨empty, bad⟩)

theorem absent_parent (old : ends w (u ++ [b]) ≠ ∅) : ends w u ≠ ∅ := by
  intro e
  exact old (Set.eq_empty_of_subset_empty (e ▸ ends_anti w (show u <+: u ++ [b] by simp)))

theorem Rows.step (h : Rows w f num a) (cut : Cut w c x) (hw : Writes w c f num x a t) :
    Rows (c :: w) (limit w c f) (advance w c f num) t := by
  have idx := h.toIndex
  have zero := h.zero
  have stable : ∀ z, ends w z ≠ ∅ → advance w c f num z = num z ∨
      (z <+: c :: w ∧ Divides w c (ends w z) ∧ advance w c f num z = f+1) := by
    intro z ne
    by_cases hz : z <+: c :: w
    · by_cases d : Divides w c (ends w z)
      · exact .inr ⟨hz, d, by simp [advance, hz, d, mt (zero z).mp ne]⟩
      exact .inl (by simp [advance, hz, d, mt (zero z).mp ne])
    exact .inl (by simp [advance, hz])
  have fresh : ∀ z, ends (c :: w) z ≠ ∅ → ends w z = ∅ → advance w c f num z = f := by
    intro z ne empty
    simp [advance, gained ne empty, (zero z).mpr empty]
  refine ⟨idx.step c, ?_, ?_, ?_, ?_, ?_⟩
  · intro u ne
    by_cases e : ends w u = ∅
    · rw [fresh _ ne e, hw.freshSize]
      exact (gained ne e).length_le
    rcases stable u e with eq | ⟨gain, d, eq⟩
    · rw [eq, hw.size u e]; exact h.upper u e
    rw [eq, (hw.copy ((cut.only d) ▸ d)).1]
    exact cut.longest u gain e
  · intro u ne
    by_cases e : ends w u = ∅
    · rw [fresh _ ne e, hw.freshSize]
      exact ⟨c :: w, idx.fresh c, rfl⟩
    rcases stable u e with eq | ⟨_, d, eq⟩
    · rw [eq, hw.size u e]
      obtain ⟨v, ev, lv⟩ := h.attain u e
      have same := (h.same _ _).mp ev
      rw [h.size_eq e, ← same] at lv
      exact ⟨v, (idx.max_kept cut (same.symm ▸ e) lv).trans ev, by rwa [h.size_eq e, ← same]⟩
    have dx : Divides w c (ends w x) := (cut.only d) ▸ d
    rw [eq, (hw.copy dx).1]
    exact ⟨x, idx.cut_id cut dx, rfl⟩
  · intro u ne b
    by_cases e : ends w u = ∅
    · rw [fresh _ ne e, hw.freshGo, eq_comm, idx.advance_zero, absent, ← edge_ends, e]
      refine ⟨by ext; simp [edge], ?_⟩
      intro pre
      obtain ⟨_, hu⟩ := List.cons_prefix_cons.mp pre
      exact (Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem (suffix_mem hu)⟩) e
    rcases stable u e with eq | ⟨_, d, eq⟩
    · rw [eq, hw.go u e]
    have dx : Divides w c (ends w x) := (cut.only d) ▸ d
    rw [eq, (hw.copy dx).2.2 b, ← (h.same _ _).mpr (cut.only d), hw.go u e]
  · have root : ends w [] ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, by simp [ends]⟩
    have no : ¬ Divides w c (ends w []) := by
      rintro ⟨_, _, y, _, ey, _, hy⟩
      have last : w.length ∈ ends w y := by rw [ey]; simp [ends]
      have empty : y = [] := by simpa [ends] using last
      simp [empty] at hy
    simpa [h.root, no, h.stop] using hw.up [] root
  · intro u b ne diff
    have parent : ends (c :: w) u ≠ ∅ := absent_parent ne
    by_cases e : ends w (u ++ [b]) = ∅
    · rw [fresh _ ne e, hw.freshUp]
      have more := gained ne e
      have old : ends w u ≠ ∅ := fun hu => diff ((fresh _ ne e).trans (fresh _ parent hu).symm)
      rw [cut.boundary ((show u <+: u ++ [b] by simp).trans more) old e more]
    have old := absent_parent e
    by_cases same : ends w (u ++ [b]) = ends w u
    · have notGain : ¬ u ++ [b] <+: c :: w := by
        intro gain
        exact diff ((idx.advance_same c _ _).mpr (refine_ends.mpr
          ⟨same, iff_of_true gain ((show u <+: u ++ [b] by simp).trans gain)⟩))
      have gain : u <+: c :: w := by
        by_contra ng
        exact diff ((idx.advance_same c _ _).mpr (refine_ends.mpr
          ⟨same, iff_of_false notGain ng⟩))
      have d : Divides w c (ends w u) := ⟨old, u, u ++ [b], rfl, same, gain, notGain⟩
      simp only [advance, if_neg notGain, if_pos gain, if_neg (mt (zero u).mp old),
        if_pos d, hw.up _ e, same]
    have keep : advance w c f num u = num u := by
      by_cases gain : u <+: c :: w
      · simp [advance, gain, mt (zero u).mp old, shorter_stable e same gain]
      · simp [advance, gain]
    rw [keep]
    have orig := h.link u b e (mt (h.same _ _).mp same)
    by_cases d : Divides w c (ends w (u ++ [b]))
    · obtain ⟨dx, ex⟩ := (cut.split_eq idx).mp d
      obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.mpr e
      have gain : u ++ [b] <+: c :: w := by
        have eq := (h.same _ _).mp ex
        have xx : x <+: w.drop k := show k ∈ ends w x from eq ▸ hk
        have le : (u ++ [b]).length ≤ x.length := by
          by_contra! lt
          have pre : u <+: u ++ [b] := by simp
          have xu := prefix_shorter xx (ends_anti w pre hk) (by simp at lt; omega)
          exact same (Set.Subset.antisymm (ends_anti w pre) (by rw [eq]; exact ends_anti w xu))
        exact (prefix_shorter hk xx le).trans cut.gain
      simp only [advance, if_pos gain, if_neg (mt (zero _).mp e), if_pos d,
        (hw.copy dx).2.1, ← ex, orig]
    · simp [advance, d, mt (zero _).mp e, hw.up _ e, orig]

theorem Rows.growth (h : Rows w f num a) (old : ends w u ≠ ∅)
    (present : a.go (num u) b ≠ 0) :
    a.go (num u) b < f ∧ a.size (num u) < a.size (a.go (num u) b) := by
  rw [h.go u old] at present ⊢
  obtain ⟨v, ev, lv⟩ := h.attain u old
  have eq : num (b :: v) = num (b :: u) := by
    apply (h.same _ _).mpr
    rw [← edge_ends, ← edge_ends, (h.same _ _).mp ev]
  have le := h.upper (b :: v) (mt (h.zero _).mpr (eq ▸ present))
  rw [eq, List.length_cons, lv] at le
  exact ⟨h.bound _, le⟩

theorem Rows.whole (h : Rows w f num a) : a.size (num w) = w.length := by
  have old : ends w w ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, by simp [ends]⟩
  obtain ⟨v, eq, lv⟩ := h.attain w old
  have vp : v <+: w := by
    have mem : 0 ∈ ends w v := by rw [(h.same _ _).mp eq]; simp [ends]
    simpa [ends] using mem
  exact Nat.le_antisymm (lv ▸ vp.length_le) (h.upper _ old)

/-- Only the root fields matter at initialization. -/
theorem initial_rows (size : a.size 1 = 0) (up : a.up 1 = 0)
    (go : ∀ b, a.go 1 b = 0) : Rows [] 2 seed a := by
  have root : ∀ u, ends [] u ≠ ∅ → u = [] := by
    intro u ne
    by_contra bad
    exact ne ((start.zero u).mp (by simp [seed, bad]))
  refine ⟨start, ?_, ?_, ?_, up, ?_⟩
  · intro u ne
    rw [root u ne]
    exact Nat.zero_le _
  · intro u ne
    rw [root u ne, start.root, size]
    exact ⟨[], rfl, rfl⟩
  · intro u ne b
    rw [root u ne, start.root, go]
    rfl
  · intro u b ne
    have := root _ ne
    simp at this

end Complexity.Language.Examples.SuffixAutomaton.Endpos
