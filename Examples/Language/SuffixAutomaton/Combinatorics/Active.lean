/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Combinatorics.Rows

/-! # Recovering the active suffix path from global observations -/

namespace Complexity.Language.Examples.SuffixAutomaton.Endpos

open scoped Classical

variable {w u v : Word} {num : Word → Nat} {f : Nat} {a : View}

private theorem last_init (u : Word) (b : Bool) :
    (u ++ [b]).inits = u.inits ++ [u ++ [b]] := by
  induction u <;> simp_all

private theorem duplicate (l : List State) (s : State) :
    (l ++ [s,s]).dedup = (l ++ [s]).dedup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x ∈ l ++ [s]
    · have h' : x ∈ l ++ [s,s] := by simpa using h
      simp only [List.cons_append, List.dedup_cons_of_mem h, List.dedup_cons_of_mem h', ih]
    · have h' : x ∉ l ++ [s,s] := by simpa using h
      simp only [List.cons_append, List.dedup_cons_of_notMem h, List.dedup_cons_of_notMem h', ih]

private theorem new_last (l : List State) (s : State) (ne : s ∉ l) :
    (l ++ [s]).dedup = l.dedup ++ [s] := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at ne
    specialize ih ne.2
    by_cases h : x ∈ l
    · have h' : x ∈ l ++ [s] := by simp [h]
      simp only [List.cons_append, List.dedup_cons_of_mem h, List.dedup_cons_of_mem h', ih]
    · have h' : x ∉ l ++ [s] := by simp [h, Ne.symm ne.1]
      simp only [List.cons_append, List.dedup_cons_of_notMem h, List.dedup_cons_of_notMem h', ih]

/-- If two nested factors have different IDs then the maximum lengths
decrease strictly. A longer representative of the smaller suffix would
force every intervening length back into the same class. -/
theorem Rows.shorter (h : Rows w f num a) (hu : u <+: w)
    (pre : v <+: u) (diff : num v ≠ num u) : a.size (num v) < u.length := by
  have old : ends w v ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem (suffix_mem (pre.trans hu))⟩
  obtain ⟨y, eq, len⟩ := h.attain v old
  have same := (h.same _ _).mp eq
  have yp : y <+: w := by
    have z : 0 ∈ ends w y := by rw [same]; exact zero_mem (suffix_mem (pre.trans hu))
    simpa [ends] using z
  by_contra! le
  have sub := ends_anti w (prefix_shorter hu yp (by omega))
  rw [same] at sub
  exact diff ((h.same _ _).mpr (Set.Subset.antisymm sub (ends_anti w pre)))

private theorem labels_exist (h : Rows w f num a) :
    ∃ label : Nat → State, label 0 = ∅ ∧ ∀ u, label (num u) = ends w u := by
  let label : Nat → State := fun i => {d | ∃ u, num u = i ∧ d ∈ ends w u}
  refine ⟨label, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro d ⟨u, e, hd⟩
    rw [(h.zero _).mp e] at hd
    exact hd
  · intro u
    ext d
    constructor
    · rintro ⟨v, ev, hd⟩
      rwa [← (h.same _ _).mp ev]
    · exact fun hd => ⟨u, rfl, hd⟩

private theorem active (h : Rows w f num a) {label : Nat → State}
    (labels : ∀ u, label (num u) = ends w u)
    (P : Nat → List Nat → Prop) (nil : P 0 [])
    (cons : ∀ {p ps}, 0 < p → p < f → (∀ s ∈ ps, a.size s < a.size p) →
      P (a.up p) ps → P p (p :: ps)) (u : Word) (hu : u <+: w) :
    ∃ ps, P (num u) ps ∧ ps.map label = (u.inits.map (ends w)).dedup.reverse ∧
      ∀ s ∈ ps, ∃ v : Word, v <+: u ∧ num v = s := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨[num []], cons ?_ (h.bound _) (by simp) ?_, by simp [labels], ?_⟩
    · rw [h.root]; decide
    · rw [h.root, h.stop]; exact nil
    · intro s hs
      exact ⟨[], by simp, (List.mem_singleton.mp hs).symm⟩
  | append_singleton u b ih =>
    have pre : u <+: u ++ [b] := by simp
    obtain ⟨ps, path, labs, members⟩ := ih (pre.trans hu)
    have old : ends w (u ++ [b]) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem (suffix_mem hu)⟩
    have carry : ∀ s ∈ ps, ∃ v : Word, v <+: u ++ [b] ∧ num v = s := by
      intro s hs
      obtain ⟨v, pv, ev⟩ := members s hs
      exact ⟨v, pv.trans pre, ev⟩
    by_cases same : num (u ++ [b]) = num u
    · refine ⟨ps, same.symm ▸ path, ?_, carry⟩
      rw [labs, last_init, List.map_append, List.map_singleton, (h.same _ _).mp same]
      have last : ∃ l : List Word, u.inits = l ++ [u] := by
        cases u using List.reverseRecOn with
        | nil => exact ⟨[], rfl⟩
        | append_singleton v d => exact ⟨v.inits, last_init v d⟩
      obtain ⟨l, hl⟩ := last
      rw [hl, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
        duplicate]
    have earlier : ∀ v : Word, v <+: u → num v ≠ num (u ++ [b]) := by
      intro v pv eq
      have sub := ends_anti w pv
      rw [(h.same _ _).mp eq] at sub
      exact same ((h.same _ _).mpr (Set.Subset.antisymm (ends_anti w pre) sub))
    refine ⟨num (u ++ [b]) :: ps, cons (Nat.pos_of_ne_zero (mt (h.zero _).mp old))
      (h.bound _) ?_ ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨v, pv, rfl⟩ := members s hs
      exact (h.shorter hu (pv.trans pre) (earlier v pv)).trans_le (h.upper _ old)
    · rw [h.link _ _ old same]; exact path
    · have ne : ends w (u ++ [b]) ∉ u.inits.map (ends w) := by
        intro mem
        obtain ⟨v, mv, e⟩ := List.mem_map.mp mem
        exact earlier v ((List.mem_inits _ _).mp mv) ((h.same _ _).mpr e)
      rw [List.map_cons, labels, labs, last_init, List.map_append, List.map_singleton,
        new_last _ _ ne, List.reverse_append, List.reverse_singleton, List.singleton_append]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | mem
      · exact ⟨_, List.prefix_refl _, rfl⟩
      · exact carry s mem

/-- Instantiate P with the table bridge's path relation. -/
theorem Rows.path (h : Rows w f num a) (P : Nat → List Nat → Prop)
    (nil : P 0 [])
    (cons : ∀ {p ps}, 0 < p → p < f → (∀ s ∈ ps, a.size s < a.size p) →
      P (a.up p) ps → P p (p :: ps)) :
    ∃ (ps : List Nat) (label : Nat → State),
      0 < num w ∧ num w < f ∧ P (num w) ps ∧ a.size (num w) = w.length ∧
      label 0 = ∅ ∧ ps.map label = chain w ∧
      (∀ c : Bool, ∀ p ∈ ps, edge w c (label p) = label (a.go p c)) ∧
      (∀ c : Bool, ∀ p ∈ ps, a.go p c ≠ 0 →
        a.go p c < f ∧ a.size p < a.size (a.go p c)) ∧
      (∀ u, label (num u) = ends w u) ∧
      (∀ u, ends w u ≠ ∅ → (num u ∈ ps ↔ u <+: w)) := by
  obtain ⟨label, null, labels⟩ := labels_exist h
  obtain ⟨ps, path, classes, members⟩ := active h labels P nil cons w (by simp)
  have old : ∀ v : Word, v <+: w → ends w v ≠ ∅ :=
    fun v hv => Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem (suffix_mem hv)⟩
  refine ⟨ps, label, Nat.pos_of_ne_zero (mt (h.zero _).mp (old w (by simp))),
    h.bound _, path, h.whole, null, classes, ?_, ?_, labels, ?_⟩
  · intro c p hp
    obtain ⟨v, hv, rfl⟩ := members p hp
    rw [h.go v (old v hv), labels, labels, edge_ends]
  · intro c p hp
    obtain ⟨v, hv, rfl⟩ := members p hp
    exact h.growth (old v hv)
  · intro u _
    constructor
    · intro mem
      obtain ⟨v, hv, eq⟩ := members _ mem
      have z := zero_mem (suffix_mem hv)
      rw [(h.same _ _).mp eq] at z
      simpa [ends] using z
    · intro hu
      have mem : ends w u ∈ ps.map label := classes.symm ▸ suffix_mem hu
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
      obtain ⟨v, _, rfl⟩ := members p hp
      rw [labels] at eq
      rwa [← (h.same _ _).mpr eq]

end Complexity.Language.Examples.SuffixAutomaton.Endpos
