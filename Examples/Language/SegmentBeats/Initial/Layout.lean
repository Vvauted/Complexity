/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Representation.Tree

/-! # Initial node labels for a perfect segment tree

Heap indices start at one. The labeling function is external data
preparation. At every internal node both children summarize the same
uncapped input as the parent.
-/

namespace Complexity.Examples.SegmentBeats.Initial
open Complexity.Language Complexity.Language.Examples.SegmentBeats

/-- Fill a subtree, retaining the supplied labels elsewhere. -/
def fill (x : Nat → Nat) (l p : Nat) (old : Nat → Stats) : Nat → Nat → Stats
  | 0 => Function.update old p (stats x l 0)
  | h+1 =>
    let left := fill x l (p+p) old h
    let both := fill x (l+2^h) (p+p+1) left h
    Function.update both p (stats x l (h+1))

variable {K l h p q n : Nat} {x : Nat → Nat} {t : Views} {e : Heap}

private theorem outside (hp : 0 < p) (away : ¬Below p q) (old : Nat → Stats) :
    fill x l p old h q = old q := by
  have ne : q ≠ p := by rintro rfl; exact away .root
  induction h generalizing l p old with
  | zero => rw [fill, Function.update_of_ne ne]
  | succ h ih =>
    have left : Below p (p+p) := .step .root (by omega) (by omega)
    have right : Below p (p+p+1) := .step .root (by omega) (by omega)
    have al : ¬ Below (p+p) q := fun d => away (left.trans d)
    have ar : ¬ Below (p+p+1) q := fun d => away (right.trans d)
    rw [fill, Function.update_of_ne ne]
    rw [ih (p := p+p+1) (by omega) ar _ (by rintro rfl; exact ar .root)]
    exact ih (p := p+p) (by omega) al _ (by rintro rfl; exact al .root)

/-- Every stored row is the summary of the original keys on its interval. -/
def Clean (t : Views) (e : Heap) (x : Nat → Nat) (p l : Nat) : Nat → Prop
  | 0 => Row t e p (stats x l 0)
  | h+1 => Row t e p (stats x l (h+1)) ∧ Clean t e x (p+p) l h ∧
      Clean t e x (p+p+1) (l+2^h) h

theorem Clean.rep (a : Clean t e x p l h) (keys : Keys K x l h) :
    Rep t K e p x l h := by
  induction h generalizing p l with
  | zero => exact .leaf keys a
  | succ h ih =>
    rw [Clean] at a
    refine Rep.clean keys a.1 (ih a.2.1 ?_) (ih a.2.2 ?_)
    · intro i hi
      exact keys i (by rw [split_cells]; exact Finset.mem_union_left _ hi)
    · intro i hi
      exact keys i (by rw [split_cells]; exact Finset.mem_union_right _ hi)

/-- The highest possible leaf index is strictly below (p+1)*2^h. -/
theorem clean_of_fill (old : Nat → Stats) (hp : 0 < p) (bound : (p+1)*2^h ≤ n)
    (rows : ∀ i, Below p i → i < n → Row t e i (fill x l p old h i)) :
    Clean t e x p l h := by
  induction h generalizing l p old with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at bound
    simpa only [Clean, fill, Function.update_self] using rows p .root (by omega)
  | succ h ih =>
    have cap := (Nat.le_mul_of_pos_right (p+1) (Nat.two_pow_pos (h+1))).trans bound
    have right : (p+p+1+1)*2^h ≤ n := by
      rw [show p+p+1+1 = (p+1)*2 by omega, Nat.mul_assoc, Nat.mul_comm 2, ← pow_succ]
      exact bound
    have left := (Nat.mul_le_mul_right (2^h) (Nat.le_succ (p+p+1))).trans right
    rw [Clean]
    refine ⟨?_, ih old (by omega) left ?_, ih (fill x l (p+p) old h) (by omega) right ?_⟩
    · simpa only [fill, Function.update_self] using rows p .root (by omega)
    · intro i sub lt
      have large := sub.le
      have r := rows i ((Below.step .root (by omega) (by omega)).trans sub) lt
      rw [fill, Function.update_of_ne (show i ≠ p by omega),
        outside (by omega) (siblings hp sub)] at r
      exact r
    · intro i sub lt
      have large := sub.le
      have r := rows i ((Below.step .root (by omega) (by omega)).trans sub) lt
      rw [fill, Function.update_of_ne (show i ≠ p by omega)] at r
      exact r

end Complexity.Examples.SegmentBeats.Initial
