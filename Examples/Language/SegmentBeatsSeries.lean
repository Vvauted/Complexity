/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Amortized
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Space
import Examples.Language.SegmentBeats.Sequence

/-! # Amortized range caps as preloaded arena calls

The model is the current logical array. The four physical views are interpreted
at each returned heap. The caller supplies the initial arena and fitting requests.
Input preparation and the driver are outside the measured calls.
-/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats Ram.LanguageCompiler

variable {w h limit cursor K B : Nat} {t : Views} {x : Nat → Nat}
  {e : Heap} {entry : Ram.Source.State w} {place : Nat → Ram.Word w} {us : List Cut}

/-- Each cap returns the root total after applying that cap. -/
def capSeries (t : Views) (h : Nat) : ArenaSeries Beats.program (Nat → Nat) Cut where
  slot _ := Beats.chminId
  args _ u := rootArgs t h u
  expected x u := (stats (u.apply x) 0 h).total
  next x u := u.apply x

/-- The reply at the head and the model for the tail agree with the ordered sums. -/
theorem sums_capSeries (t : Views) (u : Cut) :
    sums x h (u :: us) =
      (capSeries t h).expected x u :: sums ((capSeries t h).next x u) h us := rfl

private theorem capsLegal (pos : ∀ u ∈ us, 0 < u.cap)
    (args : ∀ u ∈ us, EnvFits w (rootArgs t h u)) :
    (capSeries t h).Legal (fun _ u => 0 < u.cap ∧ EnvFits w (rootArgs t h u)) x us := by
  induction us generalizing x with
  | nil => trivial
  | cons u us ih =>
    exact ⟨⟨pos u (by simp), args u (by simp)⟩,
      ih (fun v hv => pos v (List.mem_cons_of_mem _ hv))
        (fun v hv => args v (List.mem_cons_of_mem _ hv))⟩

/-- A single root launch preserves the cursor and pays for the change in potential.
The depth includes the helper level even for a leaf. -/
theorem Rep.capCall {s : Session.State w limit} {u : Cut}
    (r : Rep t K s.heap 1 x 0 h) (sep : Separate t)
    (idx : 2 * 2^h ≤ B) (fit : K * 2^h < B) (width : B ≤ 2^w)
    (capacity : FunctionCapacity Beats.program Beats.chminId w (h+1) limit)
    (pos : 0 < u.cap) (args : EnvFits w (rootArgs t h u)) :
    ∃ call : (capSeries t h).Call x u s,
      Rep t K call.next.heap 1 (u.apply x) 0 h ∧ call.next.cursor = s.cursor ∧
      call.outcome.result.steps + toll * (2 * potential (u.apply x) 0 h) ≤
        toll * (2 * potential x 0 h) + (toll * (1 + 8*h) + price 0) ∧
      call.depth = h + 1 := by
  obtain ⟨f, d, trace, depth, next, _⟩ := r.visit sep (by decide) idx fit pos
  have launch : FunctionArenaLaunch Beats.program Beats.chminId (h+1) limit s.placement
      (rootArgs t h u) s.heap s.cursor s.entry := ⟨capacity, args, r.rooted u, s.arena⟩
  obtain ⟨out, ⟨value, heap⟩, same, paid, _⟩ := trace.executeAt depth width launch
  rw [← heap] at next
  have pay := Nat.mul_le_mul_left toll (step_bound x 0 h (.chmin u) pos)
  simp only [Action.visits, Action.next, Nat.mul_add toll _ (2 * potential _ _ _)] at pay
  rw [price_affine] at paid
  have cost : out.result.steps + toll * (2 * potential (u.apply x) 0 h) ≤
      toll * (2 * potential x 0 h) + (toll * (1 + 8*h) + price 0) := by
    omega
  exact ⟨⟨h+1, launch, out, value⟩, next, same, cost, rfl⟩

/-- The same run gives source replies, cumulative distinct words, peak admitted
frames and both the compositional and logarithmic instruction bounds. -/
theorem Rep.series (r : Rep t K e 1 x 0 h) (sep : Separate t)
    (idx : 2 * 2^h ≤ B) (fit : K * 2^h < B) (width : B ≤ 2^w)
    (capacity : FunctionCapacity Beats.program Beats.chminId w (h+1) limit)
    (arena : ArenaRep place cursor limit e entry)
    (pos : ∀ u ∈ us, 0 < u.cap) (args : ∀ u ∈ us, EnvFits w (rootArgs t h u)) :
    ∃ final steps accesses frames,
      (capSeries t h).Run x ⟨e, place, cursor, entry, arena⟩ us final steps accesses frames ∧
      (capSeries t h).Eval x e us final.heap ∧
      Rep t K final.heap 1 ((us.map Action.chmin).foldl Action.next x) 0 h ∧
      final.cursor = cursor ∧ frames ≤ h + 1 + 1 ∧
      (∀ address ∈ accesses, address.toNat < storage limit h) ∧
      accesses.card ≤ storage limit h ∧
      steps + toll * (2 * potential ((us.map Action.chmin).foldl Action.next x) 0 h) ≤
        toll * (us.length * (1 + 8*h) + 2 * potential x 0 h) + us.length * price 0 ∧
      steps ≤ toll * (8 * (2^h + us.length) * (1 + Nat.log 2 (2^h))) +
        us.length * price 0 := by
  obtain ⟨final, steps, accesses, frames, run, ⟨rep, same⟩, paid, peak⟩ :=
    (capSeries t h).run_amortized (cap := h + 1 + 1)
      (inv := fun y (s : Session.State w limit) => Rep t K s.heap 1 y 0 h ∧ s.cursor = cursor)
      (fun y => toll * (2 * potential y 0 h)) (fun _ _ => toll * (1 + 8*h) + price 0)
      (by
        rintro y u s ⟨tree, cur⟩ ⟨positive, fits⟩
        obtain ⟨call, next, kept, cost, depth⟩ :=
          tree.capCall (s := s) sep idx fit width capacity positive fits
        exact ⟨call, ⟨next, kept.trans cur⟩, cost, Nat.le_of_eq (congrArg Nat.succ depth)⟩)
      (current := ⟨e, place, cursor, entry, arena⟩) ⟨r, rfl⟩ (capsLegal (x := x) pos args)
  have finish : (capSeries t h).finish x us = (us.map Action.chmin).foldl Action.next x := by
    rw [List.foldl_map]
    rfl
  rw [finish] at rep
  rw [finish, ArenaSeries.charges_const, Nat.mul_add us.length, Nat.mul_left_comm us.length toll]
    at paid
  have cover : limit + frames * Ram.ABI.frameSize (programControl Beats.program) ≤
      storage limit h := Nat.add_le_add_left (Nat.mul_le_mul_right _ peak) _
  refine ⟨_, _, _, _, run, run.source, rep, same, peak,
    fun _ mem => (run.heapAccesses_below mem).trans_le cover,
    run.heapAccesses_card_le.trans cover, ?_, ?_⟩
  · rw [Nat.mul_add toll (us.length * _)]
    omega
  have envelope : us.length * (1 + 8*h) + 2 * potential x 0 h ≤
      8 * (2^h + us.length) * (1 + Nat.log 2 (2^h)) := by
    rw [Nat.log_pow (by decide : 1 < 2)]
    calc
      _ ≤ us.length * (8 + 8*h) + 8 * (2^h * (h+1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul (by decide) (potential_le x 0 h))
      _ = _ := by ring
  have bound := Nat.mul_le_mul_left toll envelope
  rw [Nat.mul_add toll (us.length * _)] at bound
  omega

/-- The root launch still needs room for all its admitted frames. -/
example {s : Session.State w limit} {u : Cut} (small : 2^w ≤ storage limit h)
    (call : (capSeries t h).Call x u s) (depth : call.depth = h + 1) : False := by
  have enough := call.launch.stackCapacity
  rw [depth] at enough
  exact Nat.not_lt_of_le small enough

example {u : Cut} (bad : ¬ EnvFits w (rootArgs t h u)) :
    ¬ (capSeries t h).Legal (fun _ v => 0 < v.cap ∧ EnvFits w (rootArgs t h v)) x
      (u :: us) := fun legal => bad legal.1.2

end Complexity.Examples.SegmentBeats
