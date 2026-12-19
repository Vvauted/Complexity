/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Bridge

/-! # Exact comparison with the end-position algorithm under canonical labels -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Endpos
open scoped Classical

/-- Stronger than needed for charging. Active states and null have unique
labels, and the maximum representative length can be read directly. -/
structure Canonical (a : Table) (f : Nat) (w : Word) (label : Nat → Endpos.State) : Prop where
  unique : ∀ {s t}, s < f → t < f → label s = label t → s = t
  length : ∀ s, 0 < s → s < f → maxLen w (label s) = len a s

variable {a t out : Table} {f p q next i r : Nat} {w : Word} {c : Bool}
  {ps : List Nat} {label : Nat → Endpos.State}

private theorem bit_lt (c : Bool) : c.toNat < 2 := by cases c <;> decide

private theorem exactRedirect (can : Canonical a f w label)
    (path : Path a f p ps) (frame : Reads a t c.toNat ps)
    (edges : ∀ s ∈ ps, edge w c (label s) = label (arc a s c.toNat))
    (targets : Targets a f c.toNat ps) (lo : 0 < q) (hi : q < f)
    (run : Walk f c.toNat out next t p q 0 r) :
    (scan w c (label q) (ps.map label)).1.length = r := by
  induction path generalizing t r with
  | nil =>
    cases run <;> first | omega | simp [scan]
  | @cons p ps pos old lt tail ih =>
    obtain ⟨l,d⟩ := frame p List.mem_cons_self
    have bound : arc a p c.toNat < f := by
      by_cases e : arc a p c.toNat = 0
      · omega
      exact (targets p List.mem_cons_self e).1
    rw [List.map_cons, scan, edges p List.mem_cons_self]
    cases run with
    | root => omega
    | redirect _ _ _ _ hit rest =>
      have eq := d.symm.trans hit
      rw [eq, if_pos rfl]
      rw [l] at rest
      exact congrArg Nat.succ (ih (frame.advance (bit_lt c) lt)
        (fun s hs => edges s (List.mem_cons_of_mem _ hs))
        (fun s hs => targets s (List.mem_cons_of_mem _ hs)) rest)
    | done _ _ _ stop _ _ =>
      have ne : label (arc a p c.toNat) ≠ label q := by
        intro e
        exact (stop.resolve_left (Nat.ne_of_gt pos)) (d.trans (can.unique bound hi e))
      rw [if_neg ne]
      rfl
    | direct | split => omega

private theorem exactScan (can : Canonical a f w label) (null : label 0 = ∅)
    (path : Path a f p ps) (frame : Scan a t f c.toNat ps)
    (edges : ∀ s ∈ ps, edge w c (label s) = label (arc a s c.toNat))
    (targets : Targets a f c.toNat ps) (run : Walk f c.toNat out next t p 0 i r) :
    let cut := scan w c ∅ (ps.map label)
    (cut.1.length, (redirects w c cut.2).length) = (i, r) := by
  induction path generalizing t i r with
  | nil =>
    cases run <;> first | omega | simp [scan, redirects]
  | @cons p ps pos old lt tail ih =>
    obtain ⟨l,d⟩ := frame.reads p List.mem_cons_self
    have e := edges p List.mem_cons_self
    dsimp only
    rw [List.map_cons, scan]
    have hit : ∀ {q}, arc t p c.toNat = q → 0 < q → q < f →
        edge w c (label p) ≠ ∅ ∧ edge w c (label p) = label q ∧
        (maxLen w (label p) + 1 = maxLen w (label q) ↔ len t p + 1 = len t q) := by
      intro q eq lo hi
      rw [e, d.symm.trans eq, can.length p pos old, can.length q lo hi,
        frame.lengths p old, frame.lengths q hi]
      exact ⟨fun bad => (Nat.ne_of_gt lo) (can.unique hi (by omega) (bad.trans null.symm)),
        rfl, Iff.rfl⟩
    cases run with
    | root => omega
    | install _ _ miss rest =>
      rw [if_pos (e.trans ((congrArg label (d.symm.trans miss)).trans null))]
      rw [l] at rest
      have recEq := ih (frame.advance (bit_lt c) lt)
        (fun s hs => edges s (List.mem_cons_of_mem _ hs))
        (fun s hs => targets s (List.mem_cons_of_mem _ hs)) rest
      exact congrArg (fun z : Nat × Nat => (z.1+1,z.2)) recEq
    | direct _ _ eq lo hi test _ _ =>
      obtain ⟨ne, dest, same⟩ := hit eq lo hi
      rw [if_neg ne]
      simp only [redirects, dest, if_pos (same.mpr test)]
      rfl
    | split _ _ eq lo hi test _ rest =>
      obtain ⟨ne, dest, same⟩ := hit eq lo hi
      have long := (targets p List.mem_cons_self (by omega)).2
      rw [d.symm.trans eq] at long
      have red := exactRedirect can (.cons pos old lt tail)
        (frame.reads.split (bit_lt c) (.cons pos old lt tail) long) edges targets lo hi rest
      rw [if_neg ne]
      simp only [redirects, dest, if_neg (mt same.mp test)]
      exact congrArg (fun n => (0,n)) red
    | redirect | done => omega

theorem Represents.exact_updates (h : Represents a p f w ps label)
    (can : Canonical a f w label) (e : Extension a p f c.toNat out next i r) :
    updates w c = (i,r) := by
  unfold updates
  rw [← h.classes]
  exact exactScan can h.null h.path (Scan.start h.path e.binary) (h.edges c) (h.targets c) e.walk

end Complexity.Language.Examples.SuffixAutomaton.Bridge
