/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Program

/-! # Heap-level witnesses for the three branches of range chmin

B is a strict bound on data and intermediate arithmetic, independent of
the machine. Depth counts recursive edges, visits count actual calls.
-/

namespace Complexity.Language.Examples.SegmentBeats

/-- The four handles remain fixed across calls. -/
structure Views where
  mx : Buffer .nat
  snd : Buffer .nat
  cnt : Buffer .nat
  sm : Buffer .nat

def action (lo hi ql qr cap top second : Nat) : Nat :=
  if hi ≤ ql then 0 else if qr ≤ lo then 0 else if top ≤ cap then 0 else
  if lo < ql then 2 else if qr < hi then 2 else if second < cap then 1 else 2

/-- Both writes happen even if the cap is ineffective. -/
inductive Lower (t : Views) (B p cap : Nat) (h : Heap) : Nat → Heap → Prop where
  | mk {x u s : Nat} {k f : Heap}
      (mx : h.read t.mx p = .ok x) (cnt : h.read t.cnt p = .ok u)
      (sm : h.read t.sm p = .ok s)
      (fx : x < B) (fu : u < B) (fs : s < B) (prod : (x - cap) * u < B)
      (first : h.write t.mx p (min x cap) = .ok k)
      (last : k.write t.sm p (s - (x - cap) * u) = .ok f) :
      Lower t B p cap h (s - (x - cap) * u) f

theorem lower_unchanged {x cap : Nat} (le : x ≤ cap) (s u : Nat) :
    min x cap = x ∧ s - (x - cap) * u = s := by
  simp [min_eq_left le, Nat.sub_eq_zero_of_le le]

def runnerUp (x y a b : Nat) :=
  if x < y then max x b else if y < x then max y a else max a b

def multiplicity (x y u v : Nat) :=
  if x < y then v else if y < x then u else u + v

/-- The sum is computed from the two recursive results. -/
inductive Pull (t : Views) (B p l r ls rs : Nat) (h : Heap) : Heap → Prop where
  | mk {x y a b u v : Nat} {h₁ h₂ h₃ f : Heap}
      (xl : h.read t.mx l = .ok x) (yr : h.read t.mx r = .ok y)
      (al : h.read t.snd l = .ok a) (br : h.read t.snd r = .ok b)
      (ul : h.read t.cnt l = .ok u) (vr : h.read t.cnt r = .ok v)
      (fx : x < B) (fy : y < B) (fa : a < B) (fb : b < B)
      (counts : u + v < B) (sum : ls + rs < B)
      (ws : h.write t.sm p (ls + rs) = .ok h₁)
      (wm : h₁.write t.mx p (max x y) = .ok h₂)
      (wb : h₂.write t.snd p (runnerUp x y a b) = .ok h₃)
      (wc : h₃.write t.cnt p (multiplicity x y u v) = .ok f) :
      Pull t B p l r ls rs h f

def middle (lo hi : Nat) := lo + (hi - lo) / 2

/-- Indices after the heap are sum, final heap, visits and recursive depth. -/
inductive Visit (t : Views) (B ql qr cap : Nat) :
    Nat → Nat → Nat → Heap → Nat → Heap → Nat → Nat → Prop where
  | skip {p lo hi h x a s}
      (mx : Heap.read h t.mx p = .ok x) (snd : Heap.read h t.snd p = .ok a)
      (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 0)
      (sm : Heap.read h t.sm p = .ok s) (fs : s < B) :
      Visit t B ql qr cap p lo hi h s h 1 0
  | cut {p lo hi h x a s f}
      (mx : Heap.read h t.mx p = .ok x) (snd : Heap.read h t.snd p = .ok a)
      (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 1)
      (update : Lower t B p cap h s f) :
      Visit t B ql qr cap p lo hi h s f 1 0
  | split {p lo hi h x a sl sr h₁ h₂ h₃ h₄ ls rs f nl nr dl dr}
      (mx : Heap.read h t.mx p = .ok x) (snd : Heap.read h t.snd p = .ok a)
      (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 2)
      (indices : p + p + 1 < B)
      (pushL : Lower t B (p+p) x h sl h₁)
      (pushR : Lower t B (p+p+1) x h₁ sr h₂)
      (left : Visit t B ql qr cap (p+p) lo (middle lo hi) h₂ ls h₃ nl dl)
      (right : Visit t B ql qr cap (p+p+1) (middle lo hi) hi h₃ rs h₄ nr dr)
      (join : Pull t B p (p+p) (p+p+1) ls rs h₄ f) :
      Visit t B ql qr cap p lo hi h (ls+rs) f (nl+nr+1) (max dl dr + 1)

end Complexity.Language.Examples.SegmentBeats
