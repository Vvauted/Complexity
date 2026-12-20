/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Source
import Examples.Language.SegmentBeats.Machine.Helpers
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall

/-! # One range update layer with symbolic child prices -/

namespace Complexity.Language.Examples.SegmentBeats

open Ram.LanguageCompiler

abbrev Run (t : Views) (w limit cursor depth p lo hi ql qr cap : Nat) (h : Heap)
    (price : Nat) :=
  ArenaReturns Beats.program w limit depth Beats.chminBody
    ⟨Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap, h⟩ cursor cursor price

/-- The branch evidence carries both child contracts and their realizations,
with identical heap endpoints. -/
def Children (t : Views) (w limit cursor depth B p lo hi ql qr cap x : Nat)
    (h : Heap) (lhs rhs : Nat) : Prop :=
  p + p + 1 < B ∧
  ∃ sl sr h₁ h₂ h₃ h₄ ls rs f nl nr dl dr,
    Lower t B (p+p) x h sl h₁ ∧
    Lower t B (p+p+1) x h₁ sr h₂ ∧
    Visit t B ql qr cap (p+p) lo (middle lo hi) h₂ ls h₃ nl dl ∧
    Visit t B ql qr cap (p+p+1) (middle lo hi) hi h₃ rs h₄ nr dr ∧
    Pull t B p (p+p) (p+p+1) ls rs h₄ f ∧
    Run t w limit cursor (dl+1) (p+p) lo (middle lo hi) ql qr cap h₂ lhs ∧
    Run t w limit cursor (dr+1) (p+p+1) (middle lo hi) hi ql qr cap h₃ rhs ∧
    dl+1 ≤ depth ∧ dr+1 ≤ depth

set_option maxHeartbeats 3000000 in
/-- Infer all local charges before the invocation and its word width are known. -/
def layer (lhs rhs : Nat) : { price : Nat // ∀ {t : Views}
    {w limit cursor depth B p lo hi ql qr cap x a : Nat} {h : Heap},
    Fits t w → 2 < 2^w → B ≤ 2^w → p < 2^w → lo < 2^w → hi < 2^w →
    ql < 2^w → qr < 2^w → cap < 2^w →
    h.read t.mx p = .ok x → h.read t.snd p = .ok a → x < B → a < B →
    (action lo hi ql qr cap x a = 0 → ∃ s, h.read t.sm p = .ok s ∧ s < B) →
    (action lo hi ql qr cap x a = 1 → ∃ s f, Lower t B p cap h s f) →
    (action lo hi ql qr cap x a ≠ 0 → action lo hi ql qr cap x a ≠ 1 →
      Children t w limit cursor depth B p lo hi ql qr cap x h lhs rhs) →
    Run t w limit cursor (depth+1) p lo hi ql qr cap h price } := ⟨_, by
  intro t w limit cursor depth B p lo hi ql qr cap x a h fit two width fp flo fhi
    fql fqr fc mx snd fx fa skip cut descend
  have xf := fx.trans_le width
  have af := fa.trans_le width
  have fm := fit.mx
  have fs := fit.snd
  have fnc := fit.cnt
  have ft := fit.sm
  unfold Run
  apply ArenaReturns.read (kind := .nat) (value := x)
  · exact mx
  · exact fm
  · exact xf
  apply ArenaReturns.read (kind := .nat) (value := a)
  · exact snd
  · exact fs
  · exact af
  arena_call +guards using (routePrice.property two flo fhi fql fqr fc xf af),
    (route_total lo hi ql qr cap x a h)
  · obtain ⟨s, read, small⟩ := skip (by assumption)
    exact ArenaReturns.read read ft (small.trans_le width) (ArenaReturns.ret (small.trans_le width))
  · obtain ⟨s, f, update⟩ := cut (by assumption)
    arena_call using (lowerPrice.property fit width fp fc update), (lower_total update)
  all_goals have children := descend (by assumption) (by assumption)
  all_goals have childFits := children.1.trans_le width
  · exact ⟨fp, fp, by omega⟩
  · exact ⟨by omega, by omega, childFits⟩
  · obtain ⟨indices, sl, sr, h₁, h₂, h₃, h₄, ls, rs, f, nl, nr, dl, dr,
      pushL, pushR, left, right, join, first, second, roomL, roomR⟩ := children
    have fl : p+p < 2^w := by omega
    have mid : middle lo hi < 2^w := by unfold middle; omega
    arena_call using (lowerPrice.property fit width fl xf pushL), (lower_total pushL)
    arena_call using (lowerPrice.property fit width childFits xf pushR), (lower_total pushR)
    unfold middle at mid left right
    arena_call using first, (chmin_total left)
    arena_call using second, (chmin_total right)
    arena_call using (pullPrice.property fit width fp join), (pull_total join)⟩

end Complexity.Language.Examples.SegmentBeats
