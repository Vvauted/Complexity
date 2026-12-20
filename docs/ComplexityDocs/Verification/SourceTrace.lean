/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.GuardedWrite
import Complexity.Language.Heap.CellObservation
import Complexity.Language.Tactic.SourceTrace

/-!
# Recover an update from a successful call

[Source paths](ComplexityDocs/Verification/SourcePath.html) ·
[Single-cell updates](ComplexityDocs/Verification/CellUpdate.html)

`GuardedWrite.Implementation.replace` reads a cell and returns immediately
if its value is at most the proposed replacement. Otherwise it writes and
returns the replacement. Suppose we know only that this invocation succeeded.
Can we recover the original array and explain what changed?

`source_trace success` opens one invocation. Here the guard is unknown, so
we get two cases. In each, substitute the observed result and final heap,
then recover the array and index bound from the successful read. The existing
`effect` records the minimum, the updated contents and a frame for every
other absolute cell. Only the second case has a write to justify the update.
-/

namespace ComplexityDocs.Verification.SourceTrace

open Complexity.Language Complexity.Language.Examples.GuardedWrite

variable {xs : Buffer .nat} {i replacement out : Nat} {h finish : Heap}

private theorem effectOfReturn
    (success : Implementation.replace xs i replacement h = Part.some (.ok out, finish)) :
    ∃ a, effect a xs i replacement h out finish := by
  source_trace success
  all_goals
    subst out finish
    obtain ⟨a, hi, seen, rfl⟩ := Heap.contents_of_read
      (show h.read xs i = .ok _ from by assumption)
  · exact ⟨a, hi, (Nat.min_eq_left (by assumption)).symm, Buffer.CellUpdate.unchanged seen hi⟩
  · have lt : replacement < a[i] := Nat.lt_of_not_ge (of_decide_eq_false (by assumption))
    exact ⟨a, hi, (Nat.min_eq_right lt.le).symm, Buffer.CellUpdate.of_write seen (by assumption)⟩

/-!
## Which exit ran?

A body `TotalWP` also works as input. Without the strict inequality the
write case prevents us from identifying the final heap with the initial
one. A result below the proposed replacement rules out that case because
the write branch returns exactly the replacement.
-/

private theorem returnedEarly
    (success : Implementation.replace xs i replacement h = Part.some (.ok out, finish))
    (strict : out < replacement) : finish = h := by
  have body := TotalWP.of_eval_at success
  fail_if_success solve
    | clear strict
      source_trace body
      all_goals exact Eq.symm (by assumption)
  source_trace body
  · exact Eq.symm (by assumption)
  · exact (strict.ne' (by assumption)).elim

/-!
A strict decrease gives the opposite conclusion. Reading the returned
value at the final heap contradicts the old read if we identify the heaps.
The buffer handle itself is unchanged.
-/

private theorem changed {value : Nat} (loaded : h.read xs i = .ok value)
    (smaller : replacement < value)
    (success : Implementation.replace xs i replacement h = Part.some (.ok out, finish)) :
    finish ≠ h := by
  obtain ⟨a, hi, result, update⟩ := effectOfReturn success
  intro same
  have read := update.read
  rw [same, loaded] at read
  have sameValue : value = out := Except.ok.inj read
  exact smaller.not_ge ((sameValue.trans result).trans_le (Nat.min_le_right _ _))

/-!
A fault can have a final heap too. It cannot supply a successful execution
to `source_trace`. All these conclusions concern one invocation. They give
no termination guarantee on other inputs and no machine resource bound.
-/

private theorem fault {error : Fault}
    (failed : Implementation.replace xs i replacement h = Part.some (.error error, finish)) :
    Implementation.replace xs i replacement h ≠ Part.some (.ok out, finish) := by
  fail_if_success source_trace failed
  rw [failed]
  simp

end ComplexityDocs.Verification.SourceTrace
