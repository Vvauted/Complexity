/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Representation.Path

/-! # Constructing a finite extension and its old-table visit partition -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

variable {a t : Table} {f p q b : Nat} {ps : List Nat}

/-- Prefix of old rows with equal destinations, possibly empty. -/
def Run (a : Table) (b q : Nat) (ps : List Nat) (r : Nat) : Prop :=
  ∃ xs ys : List Nat, ps = xs ++ ys ∧ xs.length = r ∧ ∀ s ∈ xs, arc a s b = q

/-- A missing prefix followed by a single non-null destination run. -/
def Visits (a : Table) (b : Nat) (ps : List Nat) (i r : Nat) : Prop :=
  ∃ xs ys : List Nat, ps = xs ++ ys ∧ xs.length = i ∧
    (∀ s ∈ xs, arc a s b = 0) ∧ ∃ q, 0 < q ∧ Run a b q ys r

private theorem emptyRun : Run a b q ps 0 :=
  ⟨[], ps, rfl, rfl, by simp⟩

private theorem emptyVisits : Visits a b ps 0 0 :=
  ⟨[], ps, rfl, rfl, by simp, 1, Nat.zero_lt_succ _, emptyRun⟩

theorem Path.redirects (path : Path a f p ps) (hb : b < 2) (lo : 0 < q) (hi : q < f)
    (frame : Reads a t b ps) :
    ∃ out r, Walk f b out (f+2) t p q 0 r ∧ Run a b q ps r := by
  induction path generalizing t with
  | nil =>
    exact ⟨t, 0, .done (by omega) lo hi (.inl rfl) rfl rfl, emptyRun⟩
  | @cons p ps pos old lt _ ih =>
    by_cases e : arc t p b = q
    · obtain ⟨out, r, walk, xs, ys, eq, size, hit⟩ :=
        ih (t := put t (4*p+2+b) (f+1)) (frame.advance hb lt)
      obtain ⟨l, d⟩ := frame p List.mem_cons_self
      rw [← l] at walk
      refine ⟨out, r+1, .redirect pos old lo hi e walk, p :: xs, ys,
        by rw [eq]; rfl, by simp [size], ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact d.symm.trans e
      exact hit s hs
    exact ⟨t, 0, .done old lo hi (.inr e) rfl rfl, emptyRun⟩

/-- Old edges strictly increase length. In particular the clone target
itself cannot belong to the remaining path. -/
def Targets (a : Table) (f b : Nat) (ps : List Nat) : Prop :=
  ∀ s ∈ ps, arc a s b ≠ 0 →
    arc a s b < f ∧ len a s < len a (arc a s b)

theorem Path.build (path : Path a f p ps) (hb : b < 2) (scan : Scan a t f b ps)
    (targets : Targets a f b ps) (room : ∀ s ∈ ps, len a s + 1 < a.size) :
    ∃ out next i r, Walk f b out next t p 0 i r ∧ Visits a b ps i r := by
  induction path generalizing t with
  | nil => exact ⟨_, _, 0, 0, .root rfl rfl, emptyVisits⟩
  | @cons p ps pos old lt tail ih =>
    obtain ⟨l, d⟩ := scan.reads p List.mem_cons_self
    by_cases e : arc a p b = 0
    · obtain ⟨out, next, i, r, walk, xs, ys, eq, size, miss, run⟩ :=
        ih (scan.advance hb lt) (fun u hu => targets u (List.mem_cons_of_mem _ hu))
          (fun u hu => room u (List.mem_cons_of_mem _ hu))
      rw [← l] at walk
      refine ⟨out, next, i+1, r, .install pos old (d.trans e) walk, p :: xs, ys,
        by rw [eq]; rfl, by simp [size], ?_, run⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact e
      exact miss u hu
    obtain ⟨hi, long⟩ := targets p List.mem_cons_self e
    have lo := Nat.pos_of_ne_zero e
    by_cases direct : len t p + 1 = len t (arc a p b)
    · exact ⟨_, _, 0, 0, .direct pos old d lo hi direct rfl rfl, emptyVisits⟩
    obtain ⟨out, r, walk, run⟩ :=
      (Path.cons pos old lt tail).redirects hb lo hi
        (scan.reads.split hb (.cons pos old lt tail) long)
    exact ⟨out, _, 0, r, .split pos old d lo hi direct
      (by rw [scan.lengths p old, scan.size]; exact room p List.mem_cons_self) walk,
      [], _, rfl, rfl, by simp, _, lo, run⟩

end Complexity.Language.Examples.SuffixAutomaton.Bridge
