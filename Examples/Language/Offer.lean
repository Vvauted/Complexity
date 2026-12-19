/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Heap.CellUpdate
import Complexity.Language.Verification.Entry
import Std.Tactic.Do

/-!
# Passing the old value of a cell to a second call

The offer changes a cell only when the new value is smaller. The caller
passes the old value to another view. Specify the second array at the
intermediate heap so that one proof works for both disjoint and aliased calls.
-/

namespace Complexity.Language.Examples.Offer
open scoped Std.Do Part.TotalCorrectness

source_program Ops where
  def lower (xs : Buffer Nat) (i : Nat) (v : Nat) : Nat := do
    let old ← xs.get i
    if v < old then
      xs.set i v
    return old

  def relay (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (j : Nat) (v : Nat) : Nat := do
    let old ← lower xs i v
    let second ← lower ys j old
    return second

/-- Return the old value and change at most this cell. -/
def effect (a : Array Nat) (xs : Buffer .nat) (i v : Nat)
    (h : Heap) (old : Nat) (finish : Heap) : Prop :=
  ∃ hi : i < a.size, old = a[i] ∧
    xs.CellUpdate h finish a i hi (min old v)

/-- Correctness and termination of the helper have no cost assumptions. -/
theorem lower_total (a : Array Nat) :
    Ops.lower_contract (fun xs i _ h => xs.Contents h a ∧ i < a.size) (effect a) := by
  apply (Ops.lower_total_iff _ _).mpr
  rintro xs i v h ⟨obs, hi⟩
  apply eval_of_triple
  rw [Ops.lower_eq]
  mvcgen
  rename_i entry same
  subst entry
  refine ⟨a, hi, obs, ?_⟩
  mvcgen
  · rename_i smaller
    refine ⟨a, hi, obs, ?_⟩
    intro finish written _
    mvcgen
    refine ⟨hi, rfl, ?_⟩
    rw [Nat.min_eq_right (of_decide_eq_true smaller).le]
    exact Buffer.CellUpdate.of_write obs written
  · rename_i larger
    have le : a[i] ≤ v := by simpa using larger
    refine ⟨hi, rfl, ?_⟩
    rw [Nat.min_eq_left le]
    exact Buffer.CellUpdate.unchanged obs hi

/-- `b` describes the second view after the first call. It need not
describe the initial heap. This is the only handoff between calls. -/
def inputs (a b : Array Nat) (xs ys : Buffer .nat) (i j v : Nat) (h : Heap) : Prop :=
  xs.Contents h a ∧ i < a.size ∧ j < b.size ∧
    ∀ old middle, effect a xs i v h old middle → ys.Contents middle b

/-- Both cell effects, indexed by their real intermediate heap and return. -/
def result (a b : Array Nat) (xs ys : Buffer .nat) (i j v : Nat)
    (h : Heap) (out : Nat) (finish : Heap) : Prop :=
  ∃ old middle, effect a xs i v h old middle ∧ effect b ys j old middle out finish

/-- The caller uses the helper contract twice without unfolding its body. -/
theorem relay_total (a b : Array Nat) : Ops.relay_contract (inputs a b) (result a b) := by
  apply (Ops.relay_total_iff _ _).mpr
  rintro xs ys i j v h ⟨left, hi, hj, next⟩
  apply eval_of_triple
  have first := Ops.lower_spec (lower_total a)
  have second := Ops.lower_spec (lower_total b)
  rw [Ops.relay_eq]
  mvcgen [first]
  rename_i entry same
  subst entry
  refine ⟨⟨left, hi⟩, ?_⟩
  intro old middle changed
  mvcgen [second]
  refine ⟨⟨next old middle changed, hj⟩, ?_⟩
  intro out finish last
  mvcgen
  exact ⟨old, middle, changed, last⟩

end Complexity.Language.Examples.Offer
