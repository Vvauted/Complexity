/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Representation.Build
import Examples.Language.SuffixAutomaton.Amortized
import Examples.Language.SuffixAutomaton.Representation.Storage

/-! # From a represented binary suffix path to charged machine extensions -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Endpos

/-- The observations needed for one extension. Only the active suffix path
needs outgoing edge equations. Destinations can be off the path. -/
structure Represents (a : Table) (last f : Nat) (w : Word)
    (ps : List Nat) (label : Nat → Endpos.State) : Prop where
  positive : 0 < last
  old : last < f
  path : Path a f last ps
  longest : len a last = w.length
  null : label 0 = ∅
  classes : ps.map label = chain w
  edges : ∀ c : Bool, ∀ p ∈ ps, edge w c (label p) = label (arc a p c.toNat)
  targets : ∀ c : Bool, Targets a f c.toNat ps

variable {a out : Table} {last f n next i r : Nat} {w : Word} {c : Bool}
  {ps : List Nat} {label : Nat → Endpos.State}

theorem Represents.semantic (h : Represents a last f w ps label)
    (v : Visits a c.toNat ps i r) : Walks w c i r :=
  Walks.of_rows label (fun s => arc a s c.toNat) ps h.null h.classes (h.edges c) v

theorem Path.le_start (h : Path a f last ps) : ∀ s ∈ ps, len a s ≤ len a last := by
  cases h with
  | nil => simp
  | cons _ _ lt _ =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.le_refl _
    exact Nat.le_of_lt (lt _ hs)

/-- Handoff to the machine and amortization theorems with the same counters. -/
theorem Represents.extend (h : Represents a last f w ps label) (store : Storage a f n)
    (growth : f ≤ 2*w.length+2) (more : w.length < n) (c : Bool) :
    ∃ out next i r, Extension a last f c.toNat out next i r ∧
      Visits a c.toNat ps i r ∧ Walks w c i r ∧ next ≤ 2*(c :: w).length+2 := by
  have hb : c.toNat < 2 := by cases c <;> decide
  have size := store.size
  have cap : 4*(f+2) ≤ a.size := by omega
  have room : len a last + 1 < a.size := by rw [h.longest]; omega
  obtain ⟨out, next, i, r, walk, visits⟩ := h.path.build hb
    (Scan.start (v := len a last + 1) h.path hb) (h.targets c)
    (fun s hs => by have := h.path.le_start s hs; omega)
  refine ⟨out, next, i, r, ⟨h.positive, h.old, hb, cap, ?_, store.small, room, walk⟩,
    visits, h.semantic visits, ?_⟩
  · exact fun k lo hi => store.spare k lo (Nat.lt_of_lt_of_le hi cap)
  · have := walk.next_id
    rw [List.length_cons]
    omega

/-- Initial representation with null and a single live root. -/
theorem initial (n : Nat) :
    let a := Array.replicate (4*(2*n+2)) 0
    Storage a 2 n ∧ Represents a 1 2 [] [1] (fun s => if s = 0 then ∅ else ends [] []) := by
  dsimp only
  refine ⟨⟨by simp, ?_, ?_⟩, ⟨by decide, by decide, ?_, ?_, rfl, ?_, ?_, ?_⟩⟩
  · intro k _ hk
    simp [Array.getD, Array.getElem_replicate]
  · intro k hk
    simp only [Array.getElem_replicate]
    omega
  · refine .cons (by decide) (by decide) (by simp) ?_
    have l : link (Array.replicate (4*(2*n+2)) 0) 1 = 0 := by
      simp [link, Array.getD, Array.getElem_replicate]
    rw [l]
    exact .nil
  · simp [len, Array.getD, Array.getElem_replicate]
  · simp [chain]
  · intro c p hp
    simp only [List.mem_singleton] at hp
    subst p
    ext d
    simp [arc, Array.getD, Array.getElem_replicate, edge]
  · intro c p _ ne
    simp [arc, Array.getD, Array.getElem_replicate] at ne

/-- A non-null suffix link cannot be a self loop on a finite valid path. -/
theorem Path.no_self (h : Path a f last ps) (pos : 0 < last) : link a last ≠ last := by
  intro eq
  cases h with
  | nil => omega
  | cons _ _ lt tail =>
    rw [eq] at tail
    have mem : ∀ {s xs}, Path a f s xs → 0 < s → s ∈ xs := by
      intro s xs path hp
      cases path with
      | nil => omega
      | cons => exact List.mem_cons_self
    exact Nat.lt_irrefl _ (lt _ (mem tail pos))

theorem no_short_table (short : a.size < 4*(f+2)) {b : Nat} :
    ¬ Extension a last f b out next i r :=
  fun h => Nat.not_le_of_lt short h.capacity

/-- Counts are forced by the machine rules even if obtained independently. -/
theorem unique_counts {b p q i' r' next' : Nat} {out' : Table}
    (run : Walk f b out next a p q i r)
    (other : Walk f b out' next' a p q i' r') : i = i' ∧ r = r' := by
  induction run generalizing out' next' i' r' <;> cases other <;> grind

/-- Recover the partition from any actual extension at this entry. -/
theorem Represents.counts (h : Represents a last f w ps label)
    (e : Extension a last f c.toNat out next i r) : Visits a c.toNat ps i r := by
  obtain ⟨_, _, _, _, walk, visits⟩ := h.path.build e.binary
    (Scan.start (v := len a last + 1) h.path e.binary) (h.targets c)
    (fun s hs => by
      have := h.path.le_start s hs
      have := e.growth
      omega)
  obtain ⟨rfl, rfl⟩ := unique_counts e.walk walk
  exact visits

/-- Consecutive table invocations. Only the representation at each input
is required. No visit partition or price is an input to this relation. -/
inductive Series : Table → Nat → Nat → Word → List Bool → Table → Nat → Nat → Nat → Prop
  | nil {a last f w} : Series a last f w [] a f 0 0
  | cons {a last f w ps label} {c : Bool} {out next i r cs final endId is rs}
      (h : Represents a last f w ps label)
      (step : Extension a last f c.toNat out next i r)
      (tail : Series out f next (c :: w) cs final endId is rs) :
      Series a last f w (c :: cs) final endId (i + is) (r + rs)

theorem Series.history {cs : List Bool} (s : Series a last f w cs out next i r) :
    History w cs i r := by
  induction s with
  | nil => exact .nil _
  | cons h e _ ih => exact .cons (h.semantic (h.counts e)) ih

theorem Series.linear {cs : List Bool} (s : Series a 1 2 [] cs out next i r) :
    i + r ≤ 3 * cs.length := s.history.linear

end Complexity.Language.Examples.SuffixAutomaton.Bridge
