/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Eval.Simp

/-! # Recursive range chmin on four preloaded arrays

Index one is the root. A parent maximum implicitly caps both children.
All values and caps are positive, leaving zero for a missing strict runner-up.
The public operation returns the new sum of its entire subtree.
-/

namespace Complexity.Language.Examples.SegmentBeats

source_program Beats where
  def route (lo : Nat) (hi : Nat) (ql : Nat) (qr : Nat)
      (cap : Nat) (top : Nat) (second : Nat) : Nat := do
    if hi ≤ ql then
      return 0
    else
      if qr ≤ lo then
        return 0
      else
        if top ≤ cap then
          return 0
        else
          if lo < ql then
            return 2
          else
            if qr < hi then
              return 2
            else
              if second < cap then
                return 1
              else
                return 2

  def lower (mx : Buffer Nat) (cnt : Buffer Nat) (sm : Buffer Nat)
      (p : Nat) (cap : Nat) : Nat := do
    let top ← mx.get p
    let count ← cnt.get p
    let total ← sm.get p
    let diff := top - cap
    let reduced := total - diff * count
    mx.set p (top - diff)
    sm.set p reduced
    return reduced

  def pull (mx : Buffer Nat) (snd : Buffer Nat) (cnt : Buffer Nat) (sm : Buffer Nat)
      (p : Nat) (l : Nat) (r : Nat) (ls : Nat) (rs : Nat) : Nat := do
    let x ← mx.get l
    let y ← mx.get r
    let a ← snd.get l
    let b ← snd.get r
    let u ← cnt.get l
    let v ← cnt.get r
    let total := ls + rs
    sm.set p total
    if x < y then
      mx.set p y
      snd.set p (x + (b - x))
      cnt.set p v
      return total
    else
      if y < x then
        mx.set p x
        snd.set p (y + (a - y))
        cnt.set p u
        return total
      else
        mx.set p x
        snd.set p (a + (b - a))
        cnt.set p (u + v)
        return total

  def chmin (mx : Buffer Nat) (snd : Buffer Nat) (cnt : Buffer Nat) (sm : Buffer Nat)
      (p : Nat) (lo : Nat) (hi : Nat) (ql : Nat) (qr : Nat) (cap : Nat) : Nat := do
    let top ← mx.get p
    let second ← snd.get p
    let action ← route lo hi ql qr cap top second
    if action == 0 then
      let old ← sm.get p
      return old
    else
      if action == 1 then
        let reduced ← lower mx cnt sm p cap
        return reduced
      else
        let l := p + p
        let r := l + 1
        let mid := lo + (hi - lo) / 2
        let pushedL ← lower mx cnt sm l top
        let pushedR ← lower mx cnt sm r top
        let ls ← chmin mx snd cnt sm l lo mid ql qr cap
        let rs ← chmin mx snd cnt sm r mid hi ql qr cap
        let total ← pull mx snd cnt sm p l r ls rs
        return total

end Complexity.Language.Examples.SegmentBeats
