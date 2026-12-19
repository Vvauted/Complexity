/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Bridge
import Examples.Language.SuffixAutomaton.Combinatorics.Rows

/-! # Maximal runs of missing and equal edges on the concrete suffix path -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Endpos

/-- The three observations of a flat row used by the global invariant. -/
def view (a : Table) : Endpos.View := ⟨len a, link a, fun s c => arc a s c.toNat⟩

/-- Relate the path observations of the machine to the global factor numbering. -/
structure Access (a : Table) (f : Nat) (w : Word) (num : Word → Nat)
    (ps : List Nat) (label : Nat → Endpos.State) : Prop where
  rows : Rows w f num (view a)
  path : Represents a (num w) f w ps label
  labels : ∀ u, label (num u) = ends w u
  ids : ∀ u, ends w u ≠ ∅ → (num u ∈ ps ↔ u <+: w)

variable {a out : Table} {f next i r p q : Nat} {w x : Word} {c : Bool}
  {num : Word → Nat} {ps xs ys zs tail : List Nat} {label : Nat → Endpos.State}

namespace Access

private theorem unique_row {s t : Nat} (nd : (ps.map label).Nodup)
    (hs : s ∈ ps) (ht : t ∈ ps) (same : label s = label t) : s = t := by
  induction ps with
  | nil => simp at hs
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hs with rfl | ls <;> rcases List.mem_cons.mp ht with rfl | lt
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨t, lt, same.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨s, ls, same⟩)).elim
    exact ih nd.2 ls lt

/-- No row on the concrete path is an unrepresented duplicate. -/
theorem origin (h : Access a f w num ps label) (hp : p ∈ ps) :
    ∃ u, ends w u ≠ ∅ ∧ num u = p := by
  have mem : label p ∈ chain w := h.path.classes ▸ List.mem_map_of_mem hp
  obtain ⟨u, pre, eq⟩ := mem_chain.mp mem
  have old : ends w u ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem (suffix_mem pre)⟩
  have nd : (ps.map label).Nodup := by rw [h.path.classes]; exact chain_nodup w
  exact ⟨u, old, unique_row nd ((h.ids _ old).mpr pre) hp ((h.labels _).trans eq)⟩

private theorem ordered (h : Access a f w num ps label) :
    ps.Pairwise (fun s t => label s ⊆ label t) := by
  have order := chain_ordered w
  rw [← h.path.classes, List.pairwise_map] at order
  exact order

private theorem arc_eq (h : Access a f w num ps label) (hp : p ∈ ps) (hq : q ∈ ps)
    (eq : edge w c (label p) = edge w c (label q)) : arc a p c.toNat = arc a q c.toNat := by
  obtain ⟨u, old, rfl⟩ := h.origin hp
  obtain ⟨v, prev, rfl⟩ := h.origin hq
  rw [h.labels, h.labels, edge_ends, edge_ends] at eq
  exact (h.rows.go u old c).trans (((h.rows.same _ _).mpr eq).trans (h.rows.go v prev c).symm)

theorem misses (h : Access a f w num ps label) (path : ps = xs ++ tail)
    (miss : ∀ s ∈ xs, arc a s c.toNat = 0) :
    ∀ t ∈ xs.map label, edge w c t = ∅ := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  rw [h.path.edges c s (by simp [path, hs]), miss s hs, h.path.null]

/-- The first nonzero concrete lookup determines the semantic cut and its
old ID. The split test compares exactly the two stored lengths. -/
theorem first (h : Access a f w num ps label) (path : ps = xs ++ p :: tail)
    (miss : ∀ s ∈ xs, arc a s c.toNat = 0) (eq : q = arc a p c.toNat) (pos : 0 < q) :
    ∃ x, Cut w c x ∧ num x = q ∧ x.length = len a p + 1 ∧
      (Divides w c (ends w x) ↔ len a p + 1 ≠ len a q) := by
  have hp : p ∈ ps := by simp [path]
  obtain ⟨u, old, pu⟩ := h.origin hp
  have dst : num (c :: u) = q := by
    rw [← h.rows.go u old c, pu]
    exact eq.symm
  have factor : ends w (c :: u) ≠ ∅ := mt (h.rows.zero _).mpr (by omega)
  have sem : edge w c (label p) = ends w (c :: u) := by
    rw [← pu, h.labels, edge_ends]
  have labeled : chain w = xs.map label ++ label p :: tail.map label := by
    rw [← h.path.classes, path, List.map_append, List.map_cons]
  obtain ⟨x, cut, size, image⟩ := Cut.hit labeled (h.misses path miss) (sem.symm ▸ factor)
  have id := ((h.rows.same _ _).mpr (image.trans sem)).trans dst
  have lp : maxLen w (label p) = len a p := by
    rw [← pu, h.labels, ← h.rows.size_eq old]
    rfl
  rw [lp] at size
  refine ⟨x,cut,id,size,?_⟩
  rw [cut.split_length, size, ← h.rows.size_eq cut.old, id]
  rfl

/-- Every missing edge lies before the first hit, by monotonicity of
the end-position images along the path. -/
theorem installed (h : Access a f w num ps label) (path : ps = xs ++ p :: tail)
    (miss : ∀ s ∈ xs, arc a s c.toNat = 0) (hit : arc a p c.toNat ≠ 0) (s : Nat) :
    s ∈ xs ↔ s ∈ ps ∧ arc a s c.toNat = 0 := by
  refine ⟨fun hs => ⟨by simp [path, hs], miss _ hs⟩, ?_⟩
  rintro ⟨hs, zero⟩
  have hp : p ∈ ps := by simp [path]
  have order := h.ordered
  rw [path, List.pairwise_append, List.pairwise_cons] at order
  rcases List.mem_append.mp (path ▸ hs : s ∈ xs ++ p :: tail) with hx | later
  · exact hx
  rcases List.mem_cons.mp later with rfl | later
  · contradiction
  have sub := edge_mono (w := w) (c := c) (order.2.1.1 s later)
  have empty : edge w c (label s) = ∅ := by rw [h.path.edges c s hs, zero, h.path.null]
  have eq := Set.eq_empty_of_subset_empty (empty ▸ sub : edge w c (label p) ⊆ ∅)
  exact (hit ((h.arc_eq hp hs (eq.trans empty.symm)).trans zero)).elim

/-- A later hit after a failed redirect test would force the tested
row itself to have the same destination. -/
theorem redirected (h : Access a f w num ps label) (path : ps = xs ++ p :: tail)
    (miss : ∀ s ∈ xs, arc a s c.toNat = 0) (eq : q = arc a p c.toNat) (pos : 0 < q)
    (part : p :: tail = ys ++ zs) (hits : ∀ s ∈ ys, arc a s c.toNat = q)
    (stop : ∀ t ts, zs = t :: ts → arc a t c.toNat ≠ q) (s : Nat) :
    s ∈ ys ↔ s ∈ ps ∧ arc a s c.toNat = q := by
  refine ⟨fun hs => ⟨by rw [path, part]; simp [hs], hits _ hs⟩, ?_⟩
  rintro ⟨hs, dest⟩
  have hp : p ∈ ps := by simp [path]
  have order := h.ordered
  rw [path, List.pairwise_append] at order
  have rest := order.2.1
  rcases List.mem_append.mp (path ▸ hs : s ∈ xs ++ p :: tail) with hx | later
  · have := miss s hx
    omega
  rw [part, List.mem_append] at later
  rcases later with yes | late
  · exact yes
  cases zs with
  | nil => simp at late
  | cons t ts =>
    have ht : t ∈ p :: tail := by rw [part]; simp
    have mem : t ∈ ps := by simp [path, ht]
    have left : label p ⊆ label t := by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Set.Subset.rfl
      exact (List.pairwise_cons.mp rest).1 t ht
    have right : label t ⊆ label s := by
      rcases List.mem_cons.mp late with rfl | late
      · exact Set.Subset.rfl
      rw [part, List.pairwise_append, List.pairwise_cons] at rest
      exact rest.2.1.1 s late
    have same : edge w c (label p) = edge w c (label s) := by
      rw [h.path.edges c p hp, h.path.edges c s hs, dest, eq]
    exact (stop t ts rfl ((h.arc_eq mem hp (same_target_between left right same)).trans eq.symm)).elim

end Access

end Complexity.Language.Examples.SuffixAutomaton.Bridge
