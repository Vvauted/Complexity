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
  apply ArenaMeasured.seq
  refine ArenaMeasured.write wr bf ip vf (tail.mono_post ?_)
  rintro _ _ _ _ ⟨v, rfl, rfl, paid⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add_left paid _⟩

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
    apply ArenaReturns.read (value := x)
    · exact mx
    · exact fit.mx
    · exact (fx.trans_le width)
    apply ArenaReturns.read (value := u)
    · exact cnt
    · exact fit.cnt
    · exact (fu.trans_le width)
    apply ArenaReturns.read (value := total)
    · exact sm
    · exact fit.sm
    · exact (fs.trans_le width)
    arena_return_step
    have top : x - (x - cap) < 2^w := by omega
    have sum : total - (x - cap) * u < 2^w := by omega
    apply storeThen (k := k)
    · exact first
    · exact fit.mx
    · exact fp
    · exact top
    exact storeThen last fit.sm fp sum (ArenaReturns.ret sum)⟩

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
    have uf : u < 2^w := by omega
    have vf : v < 2^w := by omega
    have sf := sum.trans_le width
    apply ArenaReturns.read (value := x)
    · exact xl
    · exact fit.mx
    · exact (fx.trans_le width)
    apply ArenaReturns.read (value := y)
    · exact yr
    · exact fit.mx
    · exact (fy.trans_le width)
    apply ArenaReturns.read (value := a)
    · exact al
    · exact fit.snd
    · exact (fa.trans_le width)
    apply ArenaReturns.read (value := b)
    · exact br
    · exact fit.snd
    · exact (fb.trans_le width)
    apply ArenaReturns.read (value := u)
    · exact ul
    · exact fit.cnt
    · exact uf
    apply ArenaReturns.read (value := v)
    · exact vr
    · exact fit.cnt
    · exact vf
    arena_return_step
    apply storeThen (k := h₁)
    · exact ws
    · exact fit.sm
    · exact fp
    · exact sf
    arena_return_step
    · have lt : x < y := by omega
      rw [max_eq_right lt.le] at wm
      simp only [runnerUp, multiplicity, if_pos lt, max_diff] at wb wc
      apply storeThen (k := h₂)
      · exact wm
      · exact fit.mx
      · exact fp
      · exact (fy.trans_le width)
      arena_return_step
      have bf : x + (b - x) < 2^w := by omega
      exact storeThen wb fit.snd fp bf (storeThen wc fit.cnt fp vf (ArenaReturns.ret sf))
    · have lt : y < x := by omega
      rw [max_eq_left lt.le] at wm
      simp only [runnerUp, multiplicity, if_neg (not_lt_of_ge lt.le), if_pos lt, max_diff] at wb wc
      apply storeThen (k := h₂)
      · exact wm
      · exact fit.mx
      · exact fp
      · exact (fx.trans_le width)
      arena_return_step
      have af : y + (a - y) < 2^w := by omega
      exact storeThen wb fit.snd fp af (storeThen wc fit.cnt fp uf (ArenaReturns.ret sf))
    · have eq : x = y := by omega
      subst y
      rw [max_self] at wm
      simp only [runnerUp, multiplicity, lt_self_iff_false, if_false, max_diff] at wb wc
      apply storeThen (k := h₂)
      · exact wm
      · exact fit.mx
      · exact fp
      · exact (fx.trans_le width)
      arena_return_step
      have af : a + (b - a) < 2^w := by omega
      apply storeThen (k := h₃)
      · exact wb
      · exact fit.snd
      · exact fp
      · exact af
      arena_return_step
      exact storeThen wc fit.cnt fp (counts.trans_le width) (ArenaReturns.ret sf)⟩

end Complexity.Language.Examples.SegmentBeats
