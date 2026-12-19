/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferCompiled
import Complexity.Language.Heap.CellObservation

/-!
# Composing two calls through overlapping views

The caller knows two read results. The two indices may denote different
cells inside one overlapping region, or name the same cell through different
views. The existing helper contract describes a full array. Recover its
input witness from the read and retain only the resulting local effect.
The program and its compiled call budget are unchanged.
-/

namespace Complexity.Language.Examples.Offer

open scoped Std.Do Part.TotalCorrectness
open Ram.LanguageCompiler

/-- Expose just the old value, the resulting cell and the actual footprint. -/
theorem lower_at (a : Nat) :
    Ops.lower_contract (fun xs i _ h => h.read xs i = .ok a)
      (fun xs i v h old finish => old = a ∧ finish.read xs i = .ok (min a v) ∧
        Heap.PreservesOutside {(xs.object, xs.offset + i)} h finish) := by
  apply (Ops.lower_total_iff _ _).mpr
  intro xs i v h loaded
  obtain ⟨values, hi, seen, rfl⟩ := Heap.contents_of_read loaded
  obtain ⟨old, finish, run, _, rfl, update⟩ :=
    (Ops.lower_total_iff _ _).mp (lower_total values) xs i v h ⟨seen, hi⟩
  exact ⟨_, finish, run, rfl, update.read, update.frame⟩

/-- The result of the second read depends on equality of absolute cells. -/
def cellResult (a b : Nat) (xs ys : Buffer .nat) (i j v : Nat) (h : Heap)
    (out : Nat) (finish : Heap) : Prop :=
  out = (if (xs.object, xs.offset + i) = (ys.object, ys.offset + j) then min a v else b) ∧
  finish.read xs i = .ok (min a v) ∧ finish.read ys j = .ok (min out a) ∧
  Heap.PreservesOutside ({(xs.object, xs.offset + i)} ∪ {(ys.object, ys.offset + j)})
    h finish

/-- Read through the frame at the actual handoff between the two calls. -/
theorem relay_cells (a b : Nat) :
    Ops.relay_contract (fun xs ys i j _ h => h.read xs i = .ok a ∧ h.read ys j = .ok b)
      (cellResult a b) := by
  apply (Ops.relay_total_iff _ _).mpr
  rintro xs ys i j v h ⟨left, right⟩
  apply eval_of_triple
  have first := Ops.lower_spec (lower_at a)
  rw [Ops.relay_eq]
  mvcgen [first]
  rename_i entry same
  subst entry
  refine ⟨left, ?_⟩
  intro old middle eq changed frame
  subst old
  let seen := if (xs.object, xs.offset + i) = (ys.object, ys.offset + j) then min a v else b
  have second := Ops.lower_spec (lower_at seen)
  mvcgen [second]
  refine ⟨frame.read_after_cell changed right, ?_⟩
  intro out finish returned stored last
  subst out
  mvcgen
  refine ⟨rfl, ?_, stored, frame.trans_union last⟩
  have kept : finish.read xs i = .ok
      (if (ys.object, ys.offset + j) = (xs.object, xs.offset + i) then min seen a else min a v) :=
    last.read_after_cell stored changed
  by_cases sameCell : (xs.object, xs.offset + i) = (ys.object, ys.offset + j)
  · simpa only [seen, if_pos sameCell, if_pos sameCell.symm,
      Nat.min_eq_left (show min a v ≤ a from min_le_left _ _)] using kept
  · simpa only [if_neg (Ne.symm sameCell)] using kept

/-- Obtain the two reads, the return, the union frame and the certified
instruction bound from the same machine execution. -/
theorem cells_execute {w limit : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {h : Heap} {xs ys : Buffer .nat} {i j v a b : Nat}
    (launch : FunctionLaunch Ops.program Ops.relayId 1 limit placement
      (Ops.relay_args xs ys i j v) h entry)
    (left : h.read xs i = .ok a) (right : h.read ys j = .ok b) :
    ∃ outcome : FunctionExecution Ops.program Ops.relayId limit placement
        (Ops.relay_args xs ys i j v) h entry,
      cellResult a b xs ys i j v h outcome.value outcome.heap ∧
      outcome.result.steps ≤ relayBudget.steps :=
  relayBudget.execute launch (relay_cells a b) ⟨left, right⟩

end Complexity.Language.Examples.Offer
