/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Trace
import Complexity.Language.Eval.Verification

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

/-- No word width, capacity or instruction budget is needed here. -/
theorem Visit.eval (run : Visit t B ql qr cap p lo hi h s f n d) :
    Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap h = Part.some (.ok s, f) := by
  induction run with
  | skip mx snd _ _ act sm _ =>
    rw [Beats.chmin_eq]
    simp [source_eval, mx, snd, route_eval, act, sm]
  | cut mx snd _ _ act update =>
    rw [Beats.chmin_eq]
    simp [source_eval, mx, snd, route_eval, act, update.eval]
  | split mx snd _ _ act _ pushL pushR _ _ join ihl ihr =>
    rw [Beats.chmin_eq]
    unfold middle at ihl ihr
    simp [source_eval, mx, snd, route_eval, act, pushL.eval, pushR.eval,
      show ∀ a : Nat, a.div 2 = a / 2 from fun _ => rfl, ihl, ihr, join.eval]

/-- Turn a concrete source equation into the exact callee contract. -/
theorem exactCall {σ : List Signature} {prog : Program σ} {fn : Fin σ.length}
    {args : Env σ[fn].params} {v : Value σ[fn].result}
    (eq : prog.eval fn args h = Part.some (.ok v, f)) :
    FunctionTotal prog fn (fun a k => a = args ∧ k = h)
      (fun _ _ value finish => value = v ∧ finish = f) := by
  apply FunctionTotal.iff_eval.mpr
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, _, eq, rfl, rfl⟩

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
      (fun _ _ value finish => value = s ∧ finish = f) := by
  apply exactCall
  exact run.eval

end Complexity.Language.Examples.SegmentBeats
