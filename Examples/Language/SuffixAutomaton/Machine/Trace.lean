/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Mathlib.Data.Nat.Basic

/-! # A finite, cost-independent derivation of both suffix-link walks -/

namespace Complexity.Language.Examples.SuffixAutomaton

abbrev Table := Array Nat

def len (a : Table) (p : Nat) := a.getD (4*p) 0
def link (a : Table) (p : Nat) := a.getD (4*p+1) 0
def arc (a : Table) (p b : Nat) := a.getD (4*p+2+b) 0
abbrev put (a : Table) (i v : Nat) := a.setIfInBounds i v

/-- Both edges and the original link are read before either old link changes. -/
def clone (a : Table) (f p q : Nat) : Table :=
  let c := f+1
  let t := put a (4*c) (len a p+1)
  let t := put t (4*c+1) (link a q)
  let t := put t (4*c+2) (arc a q 0)
  let t := put t (4*c+3) (arc a q 1)
  let t := put t (4*q+1) c
  put t (4*f+1) c

/-- Remaining extension from (table, position, redirect target).
The last two indices count only new edges and changed old edges. -/
inductive Walk (f b : Nat) (out : Table) (next : Nat) :
    Table → Nat → Nat → Nat → Nat → Prop
  | root {a} : out = put a (4*f+1) 1 → next = f+1 →
      Walk f b out next a 0 0 0 0
  | install {a p i r} : 0 < p → p < f → arc a p b = 0 →
      Walk f b out next (put a (4*p+2+b) f) (link a p) 0 i r →
      Walk f b out next a p 0 (i+1) r
  | direct {a p q} : 0 < p → p < f → arc a p b = q → 0 < q → q < f →
      len a p + 1 = len a q → out = put a (4*f+1) q → next = f+1 →
      Walk f b out next a p 0 0 0
  | split {a p q r} : 0 < p → p < f → arc a p b = q → 0 < q → q < f →
      len a p + 1 ≠ len a q → len a p + 1 < a.size →
      Walk f b out next (clone a f p q) p q 0 r →
      Walk f b out next a p 0 0 r
  | redirect {a p q r} : 0 < p → p < f → 0 < q → q < f → arc a p b = q →
      Walk f b out next (put a (4*p+2+b) (f+1)) (link a p) q 0 r →
      Walk f b out next a p q 0 (r+1)
  | done {a p q} : p < f → 0 < q → q < f → (p = 0 ∨ arc a p b ≠ q) →
      out = a → next = f+2 → Walk f b out next a p q 0 0

/-- Valid input and the exact table update. Spare rows exclude stale edges. -/
structure Extension (a : Table) (last f b : Nat) (out : Table) (next i r : Nat) : Prop where
  positive : 0 < last
  old : last < f
  binary : b < 2
  capacity : 4*(f+2) ≤ a.size
  spare : ∀ k, 4*f ≤ k → k < 4*(f+2) → a.getD k 0 = 0
  small : ∀ k (hk : k < a.size), a[k] < a.size
  growth : len a last + 1 < a.size
  walk : Walk f b out next (put a (4*f) (len a last+1)) last 0 i r

theorem Walk.next_id {f b out next a p q i r} (w : Walk f b out next a p q i r) :
    next = f+1 ∨ next = f+2 := by
  induction w <;> first | assumption | omega

theorem Walk.positions {f b out next a p q i r} (w : Walk f b out next a p q i r)
    (pos : 0 < f) : p < f ∧ q < f := by
  cases w <;> omega

end Complexity.Language.Examples.SuffixAutomaton
