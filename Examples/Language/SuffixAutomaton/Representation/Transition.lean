/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Representation.Update
import Examples.Language.SuffixAutomaton.Representation.Exact
import Examples.Language.SuffixAutomaton.Combinatorics.Active

/-! # Global preservation and reachable series from a zeroed binary table -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Endpos
open scoped Classical

variable {a out : Table} {f next i r n : Nat} {w x : Word} {c : Bool}
  {num : Word → Nat} {ps : List Nat} {label : Nat → Endpos.State}

/-- Instantiate the abstract descending path with the concrete table links. -/
theorem access_of_rows (h : Rows w f num (view a)) : ∃ ps label, Access a f w num ps label := by
  obtain ⟨ps,label,pos,old,path,longest,null,classes,edges,targets,labels,ids⟩ :=
    h.path (Path a f) Path.nil (fun lo hi short tail => Path.cons lo hi short tail)
  exact ⟨ps,label,h,⟨pos,old,path,longest,null,classes,edges,targets⟩,labels,ids⟩

/-- Preservation for any actual extension. No entry-path witness or
postcondition at the next table is an input. -/
theorem rows_after (h : Rows w f num (view a))
    (run : Extension a (num w) f c.toNat out next i r) :
    next = limit w c f ∧ Rows (c :: w) next (advance w c f num) (view out) := by
  obtain ⟨_,_,obs⟩ := access_of_rows h
  obtain ⟨_,cut,hn,effect⟩ := writes h obs.path obs.labels obs.ids run
  exact ⟨hn, hn.symm ▸ h.step cut effect⟩

/-- Reachable tables have no gaps in the allocated IDs. Include zero,
which is represented by every absent word. -/
structure Realized (a : Table) (f : Nat) (w : Word) (num : Word → Nat) : Prop where
  rows : Rows w f num (view a)
  covers : ∀ s, s < f → ∃ u, num u = s

namespace Realized

theorem canonical (h : Realized a f w num) (labels : ∀ u, label (num u) = ends w u) :
    Canonical a f w label := by
  constructor
  · intro s t hs ht eq
    obtain ⟨u,rfl⟩ := h.covers s hs
    obtain ⟨v,rfl⟩ := h.covers t ht
    rw [labels,labels] at eq
    exact (h.rows.same _ _).mpr eq
  · intro s pos hs
    obtain ⟨u,rfl⟩ := h.covers s hs
    have old := mt (h.rows.zero u).mpr (Nat.ne_of_gt pos)
    rw [labels]
    exact (h.rows.size_eq old).symm

/-- The longest representative keeps its ID even if a shorter word
moves to a clone. The fresh and clone IDs have explicit witnesses. -/
private theorem covers_after (h : Realized a f w num) (cut : Cut w c x) :
    ∀ s, s < limit w c f → ∃ u, advance w c f num u = s := by
  intro s hs
  have idx := h.rows.toIndex
  by_cases null : s = 0
  · exact ⟨false :: c :: w, ((idx.advance_zero c _).mpr
      (whole_fresh (c :: w) false)).trans null.symm⟩
  by_cases old : s < f
  · obtain ⟨u,rfl⟩ := h.covers s old
    have ne := mt (idx.zero _).mpr null
    obtain ⟨v,eq,size⟩ := h.rows.attain u ne
    have same := (idx.same _ _).mp eq
    rw [h.rows.size_eq ne, ← same] at size
    exact ⟨v,(idx.max_kept cut (same.symm ▸ ne) size).trans eq⟩
  by_cases fresh : s = f
  · exact ⟨c :: w,(idx.fresh c).trans fresh.symm⟩
  unfold limit at hs
  split at hs
  · rename_i found
    obtain ⟨_,d⟩ := found
    have div : Divides w c (ends w x) := (cut.only d) ▸ d
    exact ⟨x,(idx.cut_id cut div).trans (by omega)⟩
  · omega

theorem after (h : Realized a f w num) (run : Extension a (num w) f c.toNat out next i r) :
    Realized out next (c :: w) (advance w c f num) ∧ updates w c = (i,r) := by
  obtain ⟨_,_,obs⟩ := access_of_rows h.rows
  obtain ⟨_,cut,hn,effect⟩ := writes h.rows obs.path obs.labels obs.ids run
  refine ⟨?_, obs.path.exact_updates (h.canonical obs.labels) run⟩
  rw [hn]
  exact ⟨h.rows.step cut effect, h.covers_after cut⟩

/-- Construct successive extensions using the previous output as the
next input. Space for the entire stream is reserved once. -/
theorem series (h : Realized a f w num) (storage : Storage a f n)
    (growth : f ≤ 2*w.length+2) (cs : List Bool) (room : w.length + cs.length ≤ n) :
    ∃ out next i r final,
      Series a (num w) f w cs out next i r ∧ Storage out next n ∧
      Realized out next (cs.reverse ++ w) final ∧ totals w cs = (i,r) := by
  induction cs generalizing a f w num with
  | nil => exact ⟨a,f,0,0,num,.nil,storage,h,rfl⟩
  | cons c cs ih =>
    rw [List.length_cons] at room
    obtain ⟨_,_,obs⟩ := access_of_rows h.rows
    obtain ⟨mid,fresh,i,r,step,_,_,bound⟩ :=
      obs.path.extend storage growth (by omega) c
    obtain ⟨after,counts⟩ := h.after step
    obtain ⟨out,next,is,rs,final,tail,store,done,rest⟩ :=
      ih after (storage.after step) bound (by rw [List.length_cons]; omega)
    rw [h.rows.toIndex.fresh c] at tail
    refine ⟨out,next,i+is,r+rs,final,.cons obs.path step tail,store,?_,?_⟩
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using done
    · rw [totals,counts,rest]

theorem empty (n : Nat) :
    Realized (Array.replicate (4*(2*n+2)) 0) 2 [] seed := by
  refine ⟨initial_rows ?_ ?_ ?_, ?_⟩
  · simp [view,len,Array.getD,Array.getElem_replicate]
  · simp [view,link,Array.getD,Array.getElem_replicate]
  · intro b
    simp [view,arc,Array.getD,Array.getElem_replicate]
  · intro s hs
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact ⟨[false],rfl⟩
    exact ⟨[],rfl⟩

end Realized

/-- Every chronological binary input has a concrete series with a valid
final table and exactly the two semantic visit counts. -/
theorem reachable (cs : List Bool) :
    ∃ out next i r num,
      Series (Array.replicate (4*(2*cs.length+2)) 0) 1 2 [] cs out next i r ∧
      Storage out next cs.length ∧ Rows cs.reverse next num (view out) ∧
      totals [] cs = (i, r) ∧ i + r ≤ 3 * cs.length := by
  obtain ⟨out,next,i,r,num,s,store,h,eq⟩ :=
    (Realized.empty cs.length).series (initial cs.length).1 (by decide) cs (by simp)
  rw [start.root] at s
  rw [List.append_nil] at h
  exact ⟨out,next,i,r,num,s,store,h.rows,eq,s.linear⟩

end Complexity.Language.Examples.SuffixAutomaton.Bridge
