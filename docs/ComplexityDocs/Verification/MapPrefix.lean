/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.MapPrefix
import Complexity.Language.Syntax
import Complexity.Language.Verification.Entry
import Std.Tactic.Do

/-!
# Flip the first `n` flags of a borrowed buffer

[Correctness guide](ComplexityDocs/Verification.html) ·
[Framing borrowed views](ComplexityDocs/Verification/FrameAutomation.html)

The caller lends a Boolean view. The loop reads each flag, asks a helper
which value to store, and writes it back. For example, flipping two flags
of `#[true, false, true]` should give `#[false, true, true]`.
-/

namespace ComplexityDocs.Verification.MapPrefix

open Complexity.Language
open scoped Std.Do Part.TotalCorrectness

source_program Flags where
  def toggle (flag : Bool) : Bool := do
    if flag then
      return false
    else
      return true

  def flipFirst (xs : Buffer Bool) (n : Nat) : Unit := do
    for i in [:n] do
      let old ← xs.get i
      let fresh ← toggle old
      xs.set i fresh
    return

/-- The helper returns the opposite flag and leaves the caller's heap intact. -/
theorem toggle_total :
    Flags.toggle_contract (fun _ _ => True)
      (fun flag h result finish => result = !flag ∧ finish = h) := by
  apply (Flags.toggle_total_iff _ _).mpr
  intro flag h _
  refine ⟨!flag, h, ?_, rfl, rfl⟩
  rw [Flags.toggle_eq]
  cases flag <;> rfl

/-!
## Stop before the end of the view

Import `Complexity.Language.Heap.MapPrefix` for the invariant.
`xs.MapPrefix a Bool.not i h` describes **all** of `xs` on heap `h`.
Indices below `i` hold flipped values. Every later index still holds its
original value. The separate bound `i ≤ n` lets the exit proof identify
the exact stopping point even when `n < a.size`.

`current.next` supplies the witnesses for both buffer operations in
`mvcgen`. The helper contract justifies reusing the same witnesses after
the call. Pass the actual write and the result equality to `advance` to
obtain both the new prefix and the frame for disjoint views.
-/

open Flags.flipFirst_loop1 in
/-- Every fitting prefix can be flipped in place without a time budget. -/
theorem flipFirst_total (a : Array Bool) :
    Flags.flipFirst_contract (fun xs n h => xs.Contents h a ∧ n ≤ a.size)
      (fun xs n h _ finish => xs.MapPrefix a Bool.not n finish ∧
        xs.PreservesOutside h finish) := by
  apply (Flags.flipFirst_total_iff _ _).mpr
  rintro xs n initial ⟨seen, fits⟩
  let inv := fun i h => i ≤ n ∧ xs.MapPrefix a Bool.not i h
  have loop := count_frame_contract xs n id n inv
    xs.PreservesOutside Buffer.PreservesOutside.trans (xs.MapPrefix a Bool.not n)
    (by
      rw [guard_contract_iff]
      intro i h current
      rw [guard_eq]
      apply Std.Do.Triple.pure
      rintro _ rfl
      exact ⟨rfl, rfl, current, by simp⟩)
    (by
      rw [body_contract_iff]
      rintro i h ⟨⟨_, current⟩, active⟩
      have hi : i < a.size := Nat.lt_of_lt_of_le active fits
      obtain ⟨values, bound, observed, old⟩ := current.next hi
      have call := Flags.toggle_spec toggle_total
      rw [body_eq]
      mvcgen
      rename_i entry same
      subst entry
      refine ⟨values, bound, observed, ?_⟩
      mvcgen [call]
      refine ⟨trivial, ?_⟩
      intro result middle eq same
      subst middle
      mvcgen
      refine ⟨values, bound, observed, ?_⟩
      intro finish written _
      mvcgen
      obtain ⟨next, frame⟩ := current.advance hi written (eq.trans (congrArg Bool.not old))
      exact ⟨rfl, ⟨active, next⟩, frame⟩)
    (fun _ _ current stopped => (Nat.le_antisymm current.1 stopped) ▸ current.2) initial
  apply eval_of_triple
  have loopSpec := spec xs n loop
  rw [Flags.flipFirst_eq]
  mvcgen [loopSpec]
  have start : inv 0 initial := ⟨Nat.zero_le _, Buffer.MapPrefix.zero seen⟩
  all_goals simp_all [Buffer.PreservesOutside.refl]

/-!
## Observe a partial result

The caller gets an execution, the updated contents and a frame at the
same final heap. The last flag lies inside `xs`, so we recover it from
the prefix. The frame handles a different view `ys` with a separation
proof. The two views may borrow the same object.
-/

example {xs ys : Buffer .bool} {h : Heap} {b : Array Bool}
    (seen : xs.Contents h #[true, false, true])
    (other : ys.Contents h b) (apart : xs.Disjoint ys) :
    ∃ finish, Flags.flipFirst xs 2 h = Part.some (.ok (), finish) ∧
      xs.Contents finish #[false, true, true] ∧
      finish.read xs 2 = .ok true ∧ ys.Contents finish b := by
  have runOn := (Flags.flipFirst_total_iff _ _).mp (flipFirst_total #[true, false, true])
  fail_if_success have tooLong := runOn xs 4 h ⟨seen, by decide⟩
  obtain ⟨_, finish, run, current, frame⟩ := runOn xs 2 h ⟨seen, by decide⟩
  fail_if_success have full := current.done (by decide)
  exact ⟨finish, run, current.2, current.read (by decide), frame.contents apart other⟩

/-!
After any one successful step, `Heap.read_write` sees the new value and
`read_of_le` recovers an arbitrary later flag from the original array.
-/

example {xs : Buffer .bool} {a : Array Bool} {i j : Nat} {h finish : Heap}
    (current : xs.MapPrefix a Bool.not i h) (hi : i < a.size)
    (written : h.write xs i (!a[i]) = .ok finish) (later : i < j) (hj : j < a.size) :
    finish.read xs i = .ok (!a[i]) ∧ finish.read xs j = .ok a[j] := by
  obtain ⟨next, _⟩ := current.advance hi written rfl
  exact ⟨Heap.read_write written, next.read_of_le later hj⟩

/-!
## Check the bounds and the stored value

At the end, `done` gives a whole-array map. There is no next flag to
read, and a write at the cursor cannot succeed, even on an empty view.
-/

example {xs : Buffer .bool} {a : Array Bool} {h finish : Heap}
    (current : xs.MapPrefix a Bool.not a.size h) :
    xs.Contents h (a.map Bool.not) ∧ h.write xs a.size false ≠ .ok finish := by
  fail_if_success have more := current.next (by omega)
  refine ⟨current.done le_rfl, ?_⟩
  intro written
  obtain ⟨_, _, _, bound, _⟩ := Heap.write_eq_ok_iff.mp written
  exact (Nat.not_lt_of_ge current.size_eq.ge) bound

/-!
Writing back the original flag succeeds. It cannot establish the
postcondition for a flip, since the two arrays disagree at index zero.
-/

example {xs : Buffer .bool} {h : Heap} (seen : xs.Contents h #[true]) :
    ∃ finish, h.write xs 0 true = .ok finish ∧ ¬xs.MapPrefix #[true] Bool.not 1 finish := by
  obtain ⟨finish, written, unchanged⟩ := seen.write_exists (index := 0) (by decide) true
  have start := Buffer.MapPrefix.zero (f := Bool.not) seen
  fail_if_success have wrong := start.advance (by decide) written rfl
  refine ⟨finish, written, ?_⟩
  intro claimed
  have conflict := unchanged.unique (claimed.done (by decide))
  simp at conflict

end ComplexityDocs.Verification.MapPrefix
