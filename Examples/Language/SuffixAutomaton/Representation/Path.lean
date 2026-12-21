/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Trace
import Complexity.Data.Array.WriteEffect

/-! # Flat suffix paths and framing during extension -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

/-- The complete suffix path stops at null. Every proper suffix is shorter. -/
inductive Path (a : Table) (f : Nat) : Nat → List Nat → Prop
  | nil : Path a f 0 []
  | cons {p ps} : 0 < p → p < f →
      (∀ s ∈ ps, len a s < len a p) →
      Path a f (link a p) ps → Path a f p (p :: ps)

variable {a t : Table} {f p q b : Nat} {ps : List Nat}

theorem Path.active (h : Path a f p ps) : ∀ s ∈ ps, 0 < s ∧ s < f := by
  induction h with
  | nil => simp
  | cons lo hi _ _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨lo, hi⟩
    exact ih s hs

theorem Path.distinct (h : Path a f p ps) : ps.Nodup := by
  induction h with
  | nil => simp
  | cons _ _ lt _ ih =>
    exact List.nodup_cons.mpr ⟨fun hp => (Nat.lt_irrefl _) (lt _ hp), ih⟩

/-- Both scans need only the remaining links and the selected letter. -/
def Reads (a t : Table) (b : Nat) (ps : List Nat) : Prop :=
  ∀ s ∈ ps, link t s = link a s ∧ arc t s b = arc a s b

theorem away {j k v : Nat} (hne : j ≠ k) :
    (put t j v).getD k 0 = t.getD k 0 :=
  (Array.WriteEffect.single t j v).frame (fun _ => if_neg hne.symm) 0

/-- The actual ordered writes, including the priority of the two final links
over any aliased earlier cell. This equation requires no disjointness. -/
theorem clone_effect (t : Table) (f p q : Nat) :
    Array.WriteEffect t (clone t f p q) (fun k x =>
      if k = 4*f+1 then f+1 else if k = 4*q+1 then f+1 else
      if k = 4*(f+1)+3 then arc t q 1 else if k = 4*(f+1)+2 then arc t q 0 else
      if k = 4*(f+1)+1 then link t q else if k = 4*(f+1) then len t p+1 else x) := by
  unfold clone
  dsimp only
  iterate 5 apply Array.WriteEffect.thenSet
  exact Array.WriteEffect.single _ _ _

private theorem clone_below {j : Nat} (below : j < 4*f) (miss : j ≠ 4*q+1) :
    (clone t f p q).getD j 0 = t.getD j 0 := by
  apply (clone_effect t f p q).frame
  intro x
  simp (disch := omega) only [if_neg]

theorem Reads.advance {v : Nat} (h : Reads a t b (p :: ps)) (hb : b < 2)
    (lt : ∀ s ∈ ps, len a s < len a p) :
    Reads a (put t (4*p+2+b) v) b ps := by
  intro s hs
  have ne : p ≠ s := fun e => Nat.ne_of_lt (lt s hs) (congrArg (len a) e.symm)
  obtain ⟨l, d⟩ := h s (List.mem_cons_of_mem _ hs)
  simp (disch := omega) only [link, arc, away]
  exact ⟨l, d⟩

/-- The clone's write to q's link is disjoint even if q was visited earlier.
No claim is made about q's outgoing edges matching their initial values. -/
theorem Reads.split (h : Reads a t b (p :: ps)) (hb : b < 2)
    (path : Path a f p (p :: ps)) (long : len a p < len a q) :
    Reads a (clone t f p q) b (p :: ps) := by
  intro s hs
  have hi := (path.active s hs).2
  have short : len a s ≤ len a p := by
    cases path with
    | cons _ _ lt _ =>
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.le_refl _
      exact Nat.le_of_lt (lt _ hs)
  have ne : s ≠ q := fun e => Nat.ne_of_lt (Nat.lt_of_le_of_lt short long) (congrArg (len a) e)
  obtain ⟨l, d⟩ := h s hs
  unfold link arc at *
  rw [clone_below (by omega) (by omega), clone_below (by omega) (by omega)]
  exact ⟨l, d⟩

/-- Before splitting, lengths of all old states remain readable, even
when the destination is among the already visited rows. -/
structure Scan (a t : Table) (f b : Nat) (ps : List Nat) : Prop where
  reads : Reads a t b ps
  lengths : ∀ s, s < f → len t s = len a s
  size : t.size = a.size

theorem Scan.start (path : Path a f p ps) (hb : b < 2) {v : Nat} :
    Scan a (put a (4*f) v) f b ps := by
  refine ⟨?_, fun s hs => away (by omega : 4*f ≠ 4*s), by simp [put]⟩
  intro s hs
  have := (path.active s hs).2
  exact ⟨away (by omega : 4*f ≠ 4*s+1), away (by omega : 4*f ≠ 4*s+2+b)⟩

theorem Scan.advance (h : Scan a t f b (p :: ps)) (hb : b < 2)
    (lt : ∀ s ∈ ps, len a s < len a p) :
    Scan a (put t (4*p+2+b) f) f b ps := by
  refine ⟨h.reads.advance hb lt, ?_, by simp [put, h.size]⟩
  intro s hs
  exact (away (by omega : 4*p+2+b ≠ 4*s)).trans (h.lengths s hs)

end Complexity.Language.Examples.SuffixAutomaton.Bridge
