/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Representation.Runs
import Examples.Language.SuffixAutomaton.Representation.Fields

/-! # The concrete extension implements the global end-position writes -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Endpos
open scoped Classical

variable {a out : Table} {f next i r p q : Nat} {w x : Word} {c : Bool}
  {num : Word → Nat} {ps xs ys zs tail : List Nat} {label : Nat → Endpos.State}

private theorem bit (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem column {b c : Bool} : b.toNat = c.toNat ↔ b = c := by
  cases b <;> cases c <;> decide

/-- Compare the two consecutive stores to the pointwise transition
equation. This includes untouched columns and off-path factors. -/
private theorem changed (h : Access a f w num ps label) (cut : Cut w c x)
    (installed : ∀ s, s ∈ xs ↔ s ∈ ps ∧ arc a s c.toNat = 0)
    (redirected : ∀ s, s ∈ ys ↔ s ∈ ps ∧ Divides w c (ends w x) ∧ arc a s c.toNat = num x)
    (u : Word) (old : ends w u ≠ ∅) (b : Bool) :
    (if num u ∈ ys ∧ b.toNat = c.toNat then f+1 else
      if num u ∈ xs ∧ b.toNat = c.toNat then f else arc a (num u) b.toNat) =
        advance w c f num (b :: u) := by
  rw [h.rows.edge_update cut old]
  by_cases e : b = c
  · subst b
    have nz := mt (h.rows.zero x).mp cut.old
    by_cases miss : arc a (num u) c.toNat = 0
    · simp [view, installed, redirected, h.ids u old, miss, Ne.symm nz]
    · simp [view, installed, redirected, h.ids u old, miss]
      split_ifs <;> grind
  · simp [view, column, e]

private theorem plain (h : Access a f w num ps label)
    (run : Extension a (num w) f c.toNat out next i r)
    (cut : Cut w c x) (no : ¬ Divides w c (ends w x))
    (installed : ∀ s, s ∈ xs ↔ s ∈ ps ∧ arc a s c.toNat = 0)
    (result : out = put (prepared a (num w) f c.toNat xs) (4*f+1) (num x))
    (hn : next = f+1) :
    next = limit w c f ∧ Writes w c f num x (view a) (view out) := by
  have none : ¬ ∃ s, Divides w c s := by
    rintro ⟨s, d⟩
    exact no ((cut.only d) ▸ d)
  have skip : f ∉ xs := fun hf =>
    Nat.lt_irrefl f (h.path.path.active f ((installed f).mp hf).1).2
  have cap := run.capacity
  have last := h.path.longest
  have rows (s : Nat) (hs : s < f) (b : Bool) :
      len out s = len a s ∧ link out s = link a s ∧
      arc out s b.toNat = if s ∈ xs ∧ b.toNat = c.toNat then f else arc a s b.toNat := by
    have orig := prepared_old (last := num w) xs s b.toNat run.binary (bit b) hs cap
    have fin := final_link (t := prepared a (num w) f c.toNat xs)
      (num x) s b.toNat (bit b) hs.le (by simpa [prepared, put] using cap)
    rw [result, fin.1, fin.2.1, fin.2.2, if_neg hs.ne]
    exact orig
  have fresh (b : Bool) :
      len out f = w.length + 1 ∧ link out f = num x ∧ arc out f b.toNat = 0 := by
    have init := prepared_new xs b.toNat (bit b) skip run
    have fin := final_link (t := prepared a (num w) f c.toNat xs)
      (num x) f b.toNat (bit b) (Nat.le_refl f) (by simpa [prepared, put] using cap)
    rw [result, fin.1, fin.2.1, fin.2.2, if_pos rfl, init.1, init.2, last]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨by simp [hn, limit, none], fun u _ => (rows _ (h.rows.bound u) false).1, ?_, ?_,
    (fresh false).1, ?_, fun b => (fresh b).2.2, fun d => (no d).elim⟩
  · intro u _
    rw [if_neg (fun d => none ⟨_,d⟩)]
    exact (rows _ (h.rows.bound u) false).2.1
  · intro u old b
    have empty : ∀ s, s ∈ ([] : List Nat) ↔ s ∈ ps ∧ Divides w c (ends w x) ∧
        arc a s c.toNat = num x := by simp [no]
    exact (rows _ (h.rows.bound u) b).2.2.trans
      (by simpa only [List.not_mem_nil, false_and, if_false] using
        changed h cut installed empty u old b)
  · have keep : advance w c f num x = num x := by
      simp [advance, cut.gain, mt (h.rows.zero x).mp cut.old, no]
    exact (fresh false).2.1.trans keep.symm

private theorem cloned (h : Access a f w num ps label)
    (run : Extension a (num w) f c.toNat out next i r)
    (cut : Cut w c x) (div : Divides w c (ends w x))
    (hp : p < f) (size : x.length = len a p + 1)
    (installed : ∀ s, s ∈ xs ↔ s ∈ ps ∧ arc a s c.toNat = 0)
    (redirected : ∀ s, s ∈ ys ↔ s ∈ ps ∧ arc a s c.toNat = num x)
    (result : out = splitTable a (num w) f c.toNat p (num x) xs ys)
    (hn : next = f+2) :
    next = limit w c f ∧ Writes w c f num x (view a) (view out) := by
  have existsSplit : ∃ s, Divides w c s := ⟨_, div⟩
  have skip : f ∉ xs := fun hf =>
    Nat.lt_irrefl f (h.path.path.active f ((installed f).mp hf).1).2
  have bound (s : Nat) (hit : s ∈ ys) : s < f :=
    (h.path.path.active s ((redirected s).mp hit).1).2
  have fresh (b : Bool) := split_fresh (p := p) (q := num x) xs ys b.toNat (bit b)
    skip (fun hf => Nat.lt_irrefl _ (bound f hf)) run
  have rows (s : Nat) (hs : s < f) (b : Bool) := split_old (p := p) (q := num x)
    xs ys s b.toNat (bit b) hs run
  have copy (b : Bool) := split_copy (p := p) xs ys b.toNat (bit b)
    hp (h.rows.bound x) (fun hf => by have := bound _ hf; omega) run
  have untouched : num x ∉ ys := by
    intro hit
    obtain ⟨mem, eq⟩ := (redirected _).mp hit
    have nz := mt (h.rows.zero x).mp cut.old
    have long := (h.path.targets c _ mem (fun e => nz (eq.symm.trans e))).2
    rw [eq] at long
    exact Nat.lt_irrefl _ long
  rw [result]
  refine ⟨by simp [limit, existsSplit, hn], fun u _ => (rows _ (h.rows.bound u) false).1,
    ?_, ?_, (fresh false).1.trans (congrArg (· + 1) h.path.longest),
    (fresh false).2.1.trans (h.rows.toIndex.cut_id cut div).symm, fun b => (fresh b).2.2, ?_⟩
  · intro u _
    simpa only [view, cut.split_eq (u := u) h.rows.toIndex, div, true_and] using
      (rows _ (h.rows.bound u) false).2.1
  · intro u old b
    exact (rows _ (h.rows.bound u) b).2.2.trans
      (changed h cut installed (by simp only [div, true_and]; exact redirected) u old b)
  · intro _
    refine ⟨(copy false).1.trans size.symm, (copy false).2.1, ?_⟩
    intro b
    exact (copy b).2.2.trans (by
      symm
      simpa only [untouched, false_and, if_false] using (rows _ (h.rows.bound x) b).2.2)

/-- Translate all branches of the actual extension, including every old
row and the clone copied from the post-installation table. -/
theorem writes (h : Rows w f num (view a))
    (path : Represents a (num w) f w ps label)
    (labels : ∀ u, label (num u) = ends w u)
    (ids : ∀ u, ends w u ≠ ∅ → (num u ∈ ps ↔ u <+: w))
    (run : Extension a (num w) f c.toNat out next i r) :
    ∃ x, Cut w c x ∧ next = limit w c f ∧ Writes w c f num x (view a) (view out) := by
  have obs : Access a f w num ps label := ⟨h, path, labels, ids⟩
  obtain ⟨xs,rest,parts,_,miss,finish⟩ := path.path.effects
    (fun s hs ne => (path.targets c s hs ne).2) run
  cases finish with
  | root result hn _ =>
    have allMiss := obs.misses parts miss
    rw [List.append_nil] at parts
    rw [← parts, path.classes] at allMiss
    have cut := Cut.exhausted allMiss
    have no : ¬ Divides w c (ends w []) := by
      rintro ⟨_,_,y,_,ey,_,away⟩
      have last : w.length ∈ ends w y := by rw [ey]; simp [ends]
      have empty : y = [] := by simpa [ends] using last
      simp [empty] at away
    refine ⟨[],cut,plain obs run cut no (xs := xs) ?_ (by rw [h.root]; exact result) hn⟩
    intro s
    rw [parts]
    exact ⟨fun hs => ⟨hs,miss _ hs⟩, And.left⟩
  | @direct p tail q eq lo hi test result hn _ =>
    obtain ⟨x,cut,id,_,divide⟩ := obs.first parts miss eq lo
    have no : ¬ Divides w c (ends w x) := fun d => divide.mp d test
    exact ⟨x,cut,plain obs run cut no (obs.installed parts miss (by omega))
      (by rw [id]; exact result) hn⟩
  | @split p tail q ys zs eq lo hi test part _ hits stop result hn =>
    obtain ⟨x,cut,id,size,divide⟩ := obs.first parts miss eq lo
    have div := divide.mpr (Nat.ne_of_lt test)
    have hp := (path.path.active p (by simp [parts])).2
    have red := obs.redirected parts miss eq lo part hits stop
    rw [← id] at red
    exact ⟨x,cut,cloned obs run cut div hp size (obs.installed parts miss (by omega))
      red (by rw [id]; exact result) hn⟩

end Complexity.Language.Examples.SuffixAutomaton.Bridge
