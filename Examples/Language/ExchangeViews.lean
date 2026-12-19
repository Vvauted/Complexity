/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.BorrowedWrite
import Complexity.Language.Heap.UpdatedView
import Complexity.Language.Heap.Exchange
import Complexity.Language.Verification.Entry
import Std.Tactic.Do

/-!
# Exchange through arbitrary views

Read the two old values before either write. Both writes call the existing
borrowed writer. Even for overlapping views the second writer sees an array
determined by the first update. Equality of physical addresses is allowed.
-/

namespace Complexity.Language.Examples.BorrowedWrite

open scoped Std.Do Part.TotalCorrectness

source_program Pair importing Implementation where
  def exchange (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (j : Nat) : Unit := do
    let left ← xs.get i
    let right ← ys.get j
    Implementation.put xs i right
    Implementation.put ys j left
    return

/-- The precondition has no separation premise. -/
def observedPair (a b : Array Nat) (xs ys : Buffer .nat) (i j : Nat) (h : Heap) : Prop :=
  xs.Contents h a ∧ i < a.size ∧ ys.Contents h b ∧ j < b.size

/-- The result specifies both views and every cell outside the two destinations. -/
def exchanged (a b : Array Nat) (xs ys : Buffer .nat) (i j : Nat) (h : Heap)
    (_ : Unit) (finish : Heap) : Prop :=
  ∃ (hi : i < a.size) (hj : j < b.size),
    xs.Contents finish (ys.afterStore j a[i] xs (a.set i b[j])) ∧
    ys.Contents finish ((xs.afterStore i b[j] ys b).setIfInBounds j a[i]) ∧
    finish.read xs i = .ok b[j] ∧ finish.read ys j = .ok a[i] ∧
    Heap.PreservesOutside ({(xs.object, xs.offset + i)} ∪ {(ys.object, ys.offset + j)}) h finish

/-- Compose the same callee contract at the old and updated heaps. -/
theorem exchange_total (a b : Array Nat) :
    Pair.exchange_contract (observedPair a b) (exchanged a b) := by
  apply (Pair.exchange_total_iff _ _).mpr
  rintro xs ys i j h ⟨left, hi, right, hj⟩
  apply eval_of_triple
  have first := Implementation.put_spec (put_total a)
  rw [Pair.exchange_eq]
  mvcgen
  rename_i entry same
  subst entry
  refine ⟨a, hi, left, ?_⟩
  mvcgen
  refine ⟨b, hj, right, ?_⟩
  mvcgen [first]
  refine ⟨⟨left, hi⟩, ?_⟩
  rintro _ middle ⟨_, changed⟩
  obtain ⟨current, inside⟩ := changed.contents_after_at right hj
  have second := Implementation.put_spec (put_total (xs.afterStore i b[j] ys b))
  mvcgen [second]
  refine ⟨⟨current, inside⟩, ?_⟩
  rintro _ finish ⟨_, last⟩
  mvcgen
  exact ⟨hi, hj, last.contents_after changed.contents, last.contents_setIfInBounds,
    changed.exchange right hj last⟩

end Complexity.Language.Examples.BorrowedWrite
