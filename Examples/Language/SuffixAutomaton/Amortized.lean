/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# End-position classes of the suffixes of a binary word

Words are stored newest letter first. End positions are distances from the
current end. In particular the empty suffix also occurs at the left boundary.
-/

namespace Complexity.Language.Examples.SuffixAutomaton.Endpos

abbrev Word := List Bool
abbrev State := Set Nat

/-- End positions of a factor, including overlaps. -/
def ends (w u : Word) : State := {d | u <+: w.drop d}

/-- Empty means no transition. The old endpoint of the shorter word is
one place to the left of the endpoint after reading the new letter. -/
def edge (w : Word) (c : Bool) (s : State) : State :=
  {d | w[d]? = some c ∧ d + 1 ∈ s}

/-- On appending a letter, every suffix gains the current endpoint. -/
def promote (s : State) : State := {d | d = 0 ∨ ∃ i ∈ s, d = i + 1}

/-- Reading a letter depends only on the class, even when no occurrence exists. -/
theorem edge_ends (w u : Word) (c : Bool) :
    edge w c (ends w u) = ends w (c :: u) := by
  ext d
  change (w[d]? = some c ∧ u <+: w.drop (d + 1)) ↔ c :: u <+: w.drop d
  by_cases h : d < w.length
  · rw [List.drop_eq_getElem_cons h, List.cons_prefix_cons, List.getElem?_eq_getElem h]
    simp only [Option.some.injEq, eq_comm]
  · simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Suffix occurrences in the enlarged word, including the new endpoint. -/
theorem append_ends {w u : Word} (c : Bool) (hu : u <+: w) :
    ends (c :: w) (c :: u) = promote (edge w c (ends w u)) := by
  rw [edge_ends]
  ext d
  cases d with
  | zero => simp [ends, promote, hu]
  | succ i => simp [ends, promote]

open scoped Classical

/-- Distinct suffix classes, from the entire word down to the root. -/
noncomputable def chain (w : Word) : List State :=
  (w.inits.map (ends w)).dedup.reverse

theorem mem_chain {w : Word} {s : State} :
    s ∈ chain w ↔ ∃ u : Word, u <+: w ∧ ends w u = s := by
  simp [chain, List.mem_inits]

theorem chain_nodup (w : Word) : (chain w).Nodup := by
  simp only [chain, List.nodup_reverse]
  exact List.nodup_dedup _

private theorem ordered_inits (w : Word) : w.inits.Pairwise List.IsPrefix := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp [List.pairwise_map, ih]

/-- Shortening a suffix can only gain occurrences. -/
theorem chain_ordered (w : Word) : (chain w).Pairwise (· ⊆ ·) := by
  unfold chain
  rw [List.pairwise_reverse]
  apply List.Pairwise.sublist (List.dedup_sublist _)
  rw [List.pairwise_map]
  exact (ordered_inits w).imp fun h => fun ⦃_⦄ hd => h.trans hd

/-- Every new class other than the root is a promoted image of an old class. -/
theorem chain_cover {w : Word} {c : Bool} {s : State} (hs : s ∈ chain (c :: w)) :
    s = ends (c :: w) [] ∨ ∃ t ∈ chain w, s = promote (edge w c t) := by
  obtain ⟨u, hu, rfl⟩ := mem_chain.mp hs
  cases u with
  | nil => exact Or.inl rfl
  | cons b v =>
    obtain ⟨rfl, hv⟩ := List.cons_prefix_cons.mp hu
    exact Or.inr ⟨ends w v, mem_chain.mpr ⟨v, hv, rfl⟩, append_ends _ hv⟩

/-! # Old targets and the unvisited suffix links during a clone -/

theorem zero_mem {w : Word} {p : State} (hp : p ∈ chain w) : 0 ∈ p := by
  obtain ⟨u, hu, rfl⟩ := mem_chain.mp hp
  simpa [ends] using hu

theorem edge_mono {w : Word} {c : Bool} {s t : State} (h : s ⊆ t) :
    edge w c s ⊆ edge w c t :=
  fun ⦃_⦄ hd => ⟨hd.1, h hd.2⟩

/-- An old destination cannot be a class still to visit. Otherwise the
source contains zero and is closed under successor, impossible for a
transition into the finite text. -/
theorem target_ne {w : Word} {p t : State} (hp : p ∈ chain w) (later : p ⊆ t)
    (c : Bool) : edge w c p ≠ t := by
  intro eq
  have incl : p ⊆ edge w c p := by rw [eq]; exact later
  have every : ∀ d : Nat, d ∈ p := by
    intro d
    induction d with
    | zero => exact zero_mem hp
    | succ d ih => exact (incl ih).2
  have bad : w[w.length]? = some c := (incl (every w.length)).1
  simp at bad

/-- Replacing the target's link in a clone cannot change the remaining
suffix-link walk, including its current state. -/
theorem target_not_in_tail {w : Word} {p : State} {a ps : List State}
    (split : chain w = a ++ p :: ps) (c : Bool) : edge w c p ∉ p :: ps := by
  have hp : p ∈ chain w := by simp [split]
  have order := chain_ordered w
  rw [split, List.pairwise_append, List.pairwise_cons] at order
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact target_ne hp (Set.Subset.refl _) c h
  · exact target_ne hp (order.2.1.1 _ h) c rfl

/-- A later state with the original target forces every intervening
state to have that target too. -/
theorem same_target_between {w : Word} {c : Bool} {p s t : State}
    (left : p ⊆ s) (right : s ⊆ t) (same : edge w c p = edge w c t) :
    edge w c s = edge w c p := by
  apply Set.Subset.antisymm _ (edge_mono left)
  rw [same]
  exact edge_mono right

/-! # Charging two walks on the old suffix chain -/

/-- Potential counts distinct suffix classes, including the root. -/
noncomputable def depth (w : Word) : Nat := (chain w).length

theorem root_mem (w : Word) : ends w [] ∈ chain w :=
  mem_chain.mpr ⟨[], by simp, rfl⟩

theorem depth_pos (w : Word) : 0 < depth w :=
  List.length_pos_of_mem (root_mem w)

@[simp] theorem depth_empty : depth [] = 1 := by
  simp [depth, chain]

/-- The source can expose just the visited classes and their *old* targets.
On a direct link the second walk is empty. No maximality is required. -/
def Walks (w : Word) (c : Bool) (installed redirected : Nat) : Prop :=
  ∃ a b tail : List State, ∃ q : State,
    chain w = a ++ b ++ tail ∧ a.length = installed ∧ b.length = redirected ∧
    (∀ s ∈ a, edge w c s = ∅) ∧ (∀ s ∈ b, edge w c s = q)

/-- Translate a partition of old row IDs. Null denotes the empty set.
Only transitions out of the old suffix path need to be represented. -/
theorem Walks.of_rows {w : Word} {c : Bool} {i r : Nat}
    (label : Nat → State) (next : Nat → Nat) (ps : List Nat)
    (null : label 0 = ∅) (path : ps.map label = chain w)
    (edges : ∀ p ∈ ps, edge w c (label p) = label (next p))
    (visits : ∃ xs ys : List Nat, ps = xs ++ ys ∧ xs.length = i ∧
      (∀ s ∈ xs, next s = 0) ∧ ∃ q : Nat, 0 < q ∧
      ∃ zs tail : List Nat, ys = zs ++ tail ∧ zs.length = r ∧ ∀ s ∈ zs, next s = q) :
    Walks w c i r := by
  obtain ⟨xs, ys, rfl, rfl, miss, q, _, zs, tail, rfl, rfl, hit⟩ := visits
  refine ⟨xs.map label, zs.map label, tail.map label, label q, ?_,
    List.length_map _, List.length_map _, ?_, ?_⟩
  · rw [← path, List.map_append, List.map_append, List.append_assoc]
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rw [edges p (by simp [hp]), miss p hp, null]
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rw [edges p (by simp [hp]), hit p hp]

/-- The two walks each contribute at most one distinct promoted state.
The untouched tail contributes at most its length. -/
theorem Walks.charge {w : Word} {c : Bool} {i r : Nat} (h : Walks w c i r) :
    i + r + depth (c :: w) ≤ depth w + 3 := by
  obtain ⟨a, b, tail, q, split, rfl, rfl, ha, hb⟩ := h
  let cover := ends (c :: w) [] :: promote ∅ :: promote q ::
    tail.map (fun s => promote (edge w c s))
  have sub : (chain (c :: w)).toFinset ⊆ cover.toFinset := by
    intro s hs
    rw [List.mem_toFinset] at hs ⊢
    rcases chain_cover hs with rfl | ⟨t, ht, rfl⟩
    · exact List.mem_cons_self
    rw [split, List.mem_append, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · rw [ha _ ht]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [hb _ ht]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le cover)
  rw [List.toFinset_card_of_nodup (chain_nodup _)] at le
  simp only [cover, List.length_cons, List.length_map] at le
  simp only [depth, split, List.length_append]
  omega

/-- Actual successful update counts, in chronological order. -/
inductive History : Word → List Bool → Nat → Nat → Prop
  | nil (w : Word) : History w [] 0 0
  | cons {w : Word} {c : Bool} {cs : List Bool} {i r is rs : Nat}
      (step : Walks w c i r) (rest : History (c :: w) cs is rs) :
      History w (c :: cs) (i + is) (r + rs)

/-- Initial potential pays for work postponed from earlier appends. -/
theorem History.charge {w : Word} {cs : List Bool} {i r : Nat} (h : History w cs i r) :
    i + r + depth (cs.reverse ++ w) ≤ depth w + 3 * cs.length := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    have := step.charge
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    omega

theorem History.linear {cs : List Bool} {i r : Nat} (h : History [] cs i r) :
    i + r ≤ 3 * cs.length := by
  have le := h.charge
  rw [depth_empty, List.append_nil] at le
  have := depth_pos cs.reverse
  omega

/-! # Both suffix-link scans on the end-position automaton -/

/-- Maximum length in an end-position class. Only nonempty classes are
queried by the clone test. -/
noncomputable def maxLen (w : Word) (s : State) : Nat :=
  Nat.findGreatest (fun k => ∃ u : Word, u.length = k ∧ ends w u = s) w.length

/-- A missing separation premise on visit lists would allow double charging.
Already on the empty word a single old row cannot be visited twice. -/
example (c : Bool) : ¬ Walks [] c 1 1 := by
  rintro ⟨a, b, t, _, eq, ha, hb, _, _⟩
  have one := depth_empty
  simp only [depth, eq, List.length_append] at one
  omega

/-- Split at the first different target, following successive suffix links. -/
noncomputable def scan (w : Word) (c : Bool) (q : State) :
    List State → List State × List State
  | [] => ([], [])
  | p :: ps =>
    if edge w c p = q then
      (p :: (scan w c q ps).1, (scan w c q ps).2)
    else ([], p :: ps)

theorem scan_spec (w : Word) (c : Bool) (q : State) (ps : List State) :
    ps = (scan w c q ps).1 ++ (scan w c q ps).2 ∧
    (∀ s ∈ (scan w c q ps).1, edge w c s = q) ∧
    (∀ t ts, (scan w c q ps).2 = t :: ts → edge w c t ≠ q) := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    rw [scan]
    split
    · rename_i eq
      exact ⟨congrArg (p :: ·) ih.1, by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | h
        · exact eq
        · exact ih.2.1 _ h, ih.2.2⟩
    · rename_i ne
      exact ⟨rfl, by simp, by
        intro t ts h
        exact (List.cons.inj h).1 ▸ ne⟩

/-- A direct link skips the second walk. A clone redirects the entire
consecutive block with the same old target, starting at the first hit. -/
noncomputable def redirects (w : Word) (c : Bool) : List State → List State
  | [] => []
  | p :: ps =>
    let q := edge w c p
    if maxLen w p + 1 = maxLen w q then []
    else (scan w c q (p :: ps)).1

/-- Successful installations and redirections for an append. -/
noncomputable def updates (w : Word) (c : Bool) : Nat × Nat :=
  let cut := scan w c ∅ (chain w)
  (cut.1.length, (redirects w c cut.2).length)

theorem updates_walks (w : Word) (c : Bool) :
    Walks w c (updates w c).1 (updates w c).2 := by
  unfold updates
  generalize hx : scan w c ∅ (chain w) = cut
  have first := scan_spec w c ∅ (chain w)
  rw [hx] at first
  rcases cut with ⟨a, rest⟩
  refine ⟨a, redirects w c rest, ?_⟩
  cases rest with
  | nil => exact ⟨[], ∅, by simpa [redirects] using first.1, rfl, rfl, first.2.1, by simp [redirects]⟩
  | cons p ps =>
    simp only [redirects]
    split
    · exact ⟨p :: ps, ∅, by simpa using first.1, trivial, trivial, first.2.1, by simp⟩
    · have second := scan_spec w c (edge w c p) (p :: ps)
      exact ⟨(scan w c (edge w c p) (p :: ps)).2, edge w c p, by
        rw [List.append_assoc, ← second.1]
        exact first.1, trivial, trivial, first.2.1, second.2.1⟩

/-- Both work counters for a chronological stream, starting at w. -/
noncomputable def totals : Word → List Bool → Nat × Nat
  | _, [] => (0, 0)
  | w, c :: cs =>
    let here := updates w c
    let rest := totals (c :: w) cs
    (here.1 + rest.1, here.2 + rest.2)

theorem totals_history (w : Word) (cs : List Bool) :
    History w cs (totals w cs).1 (totals w cs).2 := by
  induction cs generalizing w with
  | nil => exact .nil w
  | cons c cs ih => exact .cons (updates_walks w c) (ih _)

/-- Convert separate charges per append, installation and redirection to
one coefficient. The caller must establish the cost premise independently. -/
theorem History.work_le {cs : List Bool} {i r : Nat} (h : History [] cs i r)
    {work base install redirect : Nat}
    (cost : work ≤ base * cs.length + install * i + redirect * r) :
    work ≤ (base + max install redirect * 3) * cs.length := by
  have hi := Nat.mul_le_mul_right i (le_max_left install redirect)
  have hr := Nat.mul_le_mul_right r (le_max_right install redirect)
  have le := Nat.mul_le_mul_left (max install redirect) h.linear
  rw [Nat.mul_add, ← Nat.mul_assoc] at le
  rw [Nat.add_mul]
  omega

/-- All binary streams, including every clone redirection. -/
theorem linear (cs : List Bool) :
    (totals [] cs).1 + (totals [] cs).2 ≤ 3 * cs.length :=
  (totals_history [] cs).linear

end Complexity.Language.Examples.SuffixAutomaton.Endpos
