/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Trace
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-! # Compiler-derived prices of the nonrecursive operations -/

namespace Complexity.Language.Examples.SegmentBeats

open Ram.LanguageCompiler

/-- Sequence one successful store with a returning continuation. -/
theorem storeThen {σ : List Signature} {prog : Program σ} {Γ : List Ty} {result : Ty}
    {w limit depth cursor price : Nat} {s : State Γ}
    {buf : Atom Γ (.buffer .nat)} {idx val : Atom Γ .nat} {k : Heap}
    {rest : Stmt σ Γ result}
    (wr : s.heap.write (buf.eval s.locals) (idx.eval s.locals) (val.eval s.locals) = .ok k)
    (bf : (buf.eval s.locals).length < 2^w) (ip : idx.eval s.locals < 2^w)
    (vf : val.eval s.locals < 2^w)
    (tail : ArenaReturns prog w limit depth rest ⟨s.locals, k⟩ cursor cursor price) :
    ArenaReturns prog w limit depth (.seq (.write buf idx val) rest) s cursor cursor
      (writeCodeSize + 2 + price) := by
  -- Keep the explicit index bound for callers of the original interface.
  have _ := ip
  exact ArenaReturns.write_then wr bf vf tail

/-- All descriptors must fit, including unchanged columns. -/
structure Fits (t : Views) (w : Nat) : Prop where
  mx : t.mx.length < 2^w
  snd : t.snd.length < 2^w
  cnt : t.cnt.length < 2^w
  sm : t.sm.length < 2^w

def routePrice : { price : Nat // ∀ {w limit cursor lo hi ql qr cap x a : Nat} {h : Heap},
    2 < 2^w → lo < 2^w → hi < 2^w → ql < 2^w → qr < 2^w →
    cap < 2^w → x < 2^w → a < 2^w →
    ArenaReturns Beats.program w limit 0 Beats.routeBody
      ⟨Beats.route_args lo hi ql qr cap x a, h⟩ cursor cursor price } := ⟨_, by
  intro w limit cursor lo hi ql qr cap x a h two flo fhi fql fqr fc fx fa
  arena_return_step⟩

def lowerPrice : { price : Nat // ∀ {w limit cursor B p cap s : Nat} {t : Views} {h f : Heap},
    Fits t w → B ≤ 2^w → p < 2^w → cap < 2^w → Lower t B p cap h s f →
    ArenaReturns Beats.program w limit 0 Beats.lowerBody
      ⟨Beats.lower_args t.mx t.cnt t.sm p cap, h⟩ cursor cursor price } := ⟨_, by
  intro w limit cursor B p cap s t h f fit width fp fc run
  cases run with
  | @mk x u total k _ mx cnt sm fx fu fs prod first last =>
    have eq : x - (x - cap) = min x cap := by omega
    rw [← eq] at first
    arena_return_step +access using [fit]⟩

theorem max_diff (x y : Nat) : max x y = x + (y - x) := by omega

set_option maxHeartbeats 1600000 in
def pullPrice : { price : Nat // ∀ {w limit cursor B p l r ls rs : Nat}
    {t : Views} {h f : Heap}, Fits t w → B ≤ 2^w → p < 2^w →
    Pull t B p l r ls rs h f →
    ArenaReturns Beats.program w limit 0 Beats.pullBody
      ⟨Beats.pull_args t.mx t.snd t.cnt t.sm p l r ls rs, h⟩ cursor cursor price } := ⟨_, by
  intro w limit cursor B p l r ls rs t h f fit width fp run
  cases run with
  | @mk x y a b u v h₁ h₂ h₃ _ xl yr al br ul vr fx fy fa fb counts sum ws wm wb wc =>
    arena_return_step +access using [fit]
    · have lt : x < y := by assumption
      rw [max_eq_right lt.le] at wm
      simp only [runnerUp, multiplicity, if_pos lt, max_diff] at wb wc
      arena_return_step +access
    · have lt : y < x := by assumption
      rw [max_eq_left lt.le] at wm
      simp only [runnerUp, multiplicity, if_neg (not_lt_of_ge lt.le), if_pos lt, max_diff] at wb wc
      arena_return_step +access
    · have eq : x = y := by omega
      subst y
      rw [max_self] at wm
      simp only [runnerUp, multiplicity, lt_self_iff_false, if_false, max_diff] at wb wc
      arena_return_step +access⟩

end Complexity.Language.Examples.SegmentBeats
