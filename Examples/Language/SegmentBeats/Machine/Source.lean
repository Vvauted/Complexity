/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Trace
import Complexity.Language.Eval.Pointwise
import Complexity.Language.Verification.CallEvidence
import Complexity.Language.Verification.CertifiedFold

/-! # Source execution from branch and heap witnesses -/

namespace Complexity.Language.Examples.SegmentBeats

variable {t : Views} {B p cap l r ls rs lo hi ql qr s n d : Nat} {h f : Heap}

theorem route_eval (lo hi ql qr cap x a : Nat) (h : Heap) :
    Beats.route lo hi ql qr cap x a h =
      Part.some (.ok (action lo hi ql qr cap x a), h) := by
  rw [Beats.route_eq]
  simp [source_eval, action]
  split_ifs <;> rfl

theorem Lower.eval (run : Lower t B p cap h s f) :
    Beats.lower t.mx t.cnt t.sm p cap h = Part.some (.ok s, f) := by
  cases run with
  | @mk x u total k _ mx cnt sm _ _ _ _ first last =>
    have eq : x - (x - cap) = min x cap := by omega
    rw [Beats.lower_eq]
    simp [source_eval, mx, cnt, sm, eq, first, last]

theorem add_diff (x y : Nat) : x + (y - x) = max x y := by omega

theorem Pull.eval (run : Pull t B p l r ls rs h f) :
    Beats.pull t.mx t.snd t.cnt t.sm p l r ls rs h = Part.some (.ok (ls+rs), f) := by
  cases run with
  | @mk x y a b u v _ _ _ _ xl yr al br ul vr _ _ _ _ _ _ ws wm wb wc =>
    rw [Beats.pull_eq]
    rcases lt_trichotomy x y with lt | eq | gt
    · simp only [max_eq_right lt.le, runnerUp, multiplicity, if_pos lt] at wm wb wc
      simp [source_eval, xl, yr, al, br, ul, vr, ws, lt, wm, add_diff, wb, wc]
    · subst y
      simp [runnerUp, multiplicity] at wm wb wc
      simp [source_eval, xl, yr, al, br, ul, vr, ws, wm, add_diff, wb, wc]
    · have ne := not_lt_of_ge gt.le
      simp only [max_eq_left gt.le, runnerUp, multiplicity, if_neg ne, if_pos gt] at wm wb wc
      simp [source_eval, xl, yr, al, br, ul, vr, ws, ne, gt, wm, add_diff, wb, wc]

private theorem chmin_action (t : Views) (p lo hi ql qr cap : Nat) (h : Heap) :
    Beats.program.eval Beats.chminId
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h =
    Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap h := rfl

/-- Establish the exact source call alongside any observation of a visit.
The split observer gets each child's call certificate at its own arguments
and heaps, then the two recursive observations in left-to-right order.
Choosing the constant true observation requires no resource premises. -/
def Visit.fold {t : Views} {B ql qr cap : Nat} :=
  certified_fold% (Visit t B ql qr cap) returning
    (fun p lo hi h s f _ _ => CallEvidence Beats.program Beats.chminId
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h s f) using
    [(by
      intro p lo hi h x a s mx snd _ _ act sm _
      constructor
      rw [chmin_action, Beats.chmin_eq]
      simp [source_eval, mx, snd, route_eval, act, sm]),
    (by
      intro p lo hi h x a s f mx snd _ _ act update
      constructor
      rw [chmin_action, Beats.chmin_eq]
      simp [source_eval, mx, snd, route_eval, act, update.eval]),
    (by
      intro p lo hi h x a sl sr h₁ h₂ h₃ h₄ ls rs f nl nr dl dr
        mx snd _ _ act _ pushL pushR left right join
      have l := left.success
      have r := right.success
      rw [chmin_action] at l r
      unfold middle at l r
      constructor
      rw [chmin_action, Beats.chmin_eq]
      simp [source_eval, mx, snd, route_eval, act, pushL.eval, pushR.eval,
        show ∀ a : Nat, a.div 2 = a / 2 from fun _ => rfl, l, r, join.eval])]

/-- The source projection does not require any resource observation. -/
theorem Visit.evidence (run : Visit t B ql qr cap p lo hi h s f n d) :
    CallEvidence Beats.program Beats.chminId
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h s f :=
  (run.fold (fun _ _ _ _ _ _ _ _ => True) (by intros; trivial)
    (by intros; trivial) (by intros; trivial)).1

/-- No word width, capacity or instruction budget is needed here. -/
theorem Visit.eval (run : Visit t B ql qr cap p lo hi h s f n d) :
    Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap h = Part.some (.ok s, f) :=
  run.evidence.success

/-- Turn a concrete source equation into the exact callee contract. -/
theorem exactCall {σ : List Signature} {prog : Program σ} {fn : Fin σ.length}
    {args : Env σ[fn].params} {v : Value σ[fn].result}
    (eq : prog.eval fn args h = Part.some (.ok v, f)) :
    FunctionTotal prog fn (fun a k => a = args ∧ k = h)
      (fun _ _ value finish => value = v ∧ finish = f) :=
  CallEvidence.total ⟨eq⟩

theorem route_total (lo hi ql qr cap x a : Nat) (h : Heap) :
    FunctionTotal Beats.program Beats.routeId
      (fun args k => args = Beats.route_args lo hi ql qr cap x a ∧ k = h)
      (fun _ _ value finish => value = action lo hi ql qr cap x a ∧ finish = h) := by
  apply exactCall
  exact route_eval lo hi ql qr cap x a h

theorem lower_total (run : Lower t B p cap h s f) :
    FunctionTotal Beats.program Beats.lowerId
      (fun args k => args = Beats.lower_args t.mx t.cnt t.sm p cap ∧ k = h)
      (fun _ _ value finish => value = s ∧ finish = f) := by
  apply exactCall
  exact run.eval

theorem pull_total (run : Pull t B p l r ls rs h f) :
    FunctionTotal Beats.program Beats.pullId
      (fun args k => args = Beats.pull_args t.mx t.snd t.cnt t.sm p l r ls rs ∧ k = h)
      (fun _ _ value finish => value = ls + rs ∧ finish = f) := by
  apply exactCall
  exact run.eval

theorem chmin_total (run : Visit t B ql qr cap p lo hi h s f n d) :
    FunctionTotal Beats.program Beats.chminId
      (fun args k => args = Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap ∧ k = h)
      (fun _ _ value finish => value = s ∧ finish = f) :=
  run.evidence.total

end Complexity.Language.Examples.SegmentBeats
