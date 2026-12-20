/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.CellUpdate
import Complexity.Language.Tactic.Observations

/-!
# Selecting evidence for a proof

A call updates one cell. Keep the writer's new contents and read from a
separate view at the returned heap. Both views may share one object.

Use `with_observations [update, reader, ready] => tactic` to give the tactic
immediate proof fields. Here `update` proves a record, `reader` is data with a
proof of its contents, and `Ready` unfolds to a conjunction. Select a nested
record explicitly if its own fields are needed.

The two calls below still specify how to transport the contents and read
the cell. The four holes ask for the updated contents, separation, original
reader contents and index bound. Each follows by `assumption`.
-/

namespace ComplexityDocs.Verification.SelectedEvidence

open Complexity.Language

variable {τ : CellTy} {xs : Buffer τ} {initial finish : Heap}
  {values saved : Array (CellValue τ)} {i j : Nat} {hi : i < values.size}
  {new : CellValue τ}

/-- The reader avoids the writer and the requested element exists. -/
def Ready (writer reader : Buffer τ) (ys : Array (CellValue τ)) (index : Nat) : Prop :=
  writer.Disjoint reader ∧ index < ys.size

/-- Observe both views after the same call. -/
theorem observe (update : xs.CellUpdate initial finish values i hi new)
    (reader : {ys : Buffer τ // ys.Contents initial saved})
    (ready : Ready xs reader.val saved j) :
    xs.Contents finish (values.set i new hi) ∧
      finish.read reader.val j = .ok (saved[j]'ready.2) := by
  with_observations [update, reader, ready] =>
    refine ⟨?_, (update.contents_of_disjoint ?_ ?_).read ?_⟩ <;> assumption

/-! ## What selection rejects

Both selections must fail before the body runs, even though `skip` succeeds.
-/

set_option linter.unreachableTactic false in
example {P Q : Prop} (_conditional : P → Q) (_n : Nat) : Q → Q := by
  fail_if_success with_observations [_n] => skip
  fail_if_success with_observations [(show Q from ?_)] => skip
  intro h
  exact h

-- A conditional remains conditional. Only the right alternative is supplied.
example {P Q : Prop} (conditional : P → Q) : P → Q := by
  suffices Q ∨ (P → Q) from fun p => this.elim id (· p)
  fail_if_success with_observations [conditional] => (left; assumption)
  exact Or.inr conditional

-- The second goal still needs an explicit projection.
example {P Q : Prop} (pair : P ∧ Q) : Q ∧ Q := by
  constructor
  · with_observations [pair] => assumption
  · fail_if_success assumption
    exact pair.2

end ComplexityDocs.Verification.SelectedEvidence
