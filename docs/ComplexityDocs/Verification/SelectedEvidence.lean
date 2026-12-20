/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Buffer.Prepare
import Complexity.Language.Heap.CellUpdate
import Complexity.Language.Tactic.ObservationRules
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

/-! ## Reading after a store

The scalar store takes a buffer, an index and a value. For that known
argument tuple, `write_eval_iff` turns the call into an equation on the
actual heaps. Unfolding `Ready` inside the reader's input exposes the
separation and index proofs under a second conjunction.

`expose_observations` adds the resulting facts to the current goal and
keeps the original proofs. The frame rule still needs the successful
write, the reader's original contents and separation. Only then can
we use the index bound to read at `finish`.
-/

open Buffer.Prepare

/-- Read back the stored value and a cell of a disjoint view after the same call. -/
theorem readAfterStore (writer reader : Buffer .nat) (data : Array Nat) (value : Nat)
    (called : writeProgram.eval writeEntry (writeArgs writer i value) initial =
      Part.some (.ok (), finish))
    (input : reader.Contents initial data ∧ Ready writer reader data j) :
    finish.read writer i = .ok value ∧
      ∃ bound : j < data.size, finish.read reader j = .ok (data[j]'bound) := by
  expose_observations [called, input] simp [write_eval_iff, Ready]
  have written : initial.write writer i value = .ok finish := by assumption
  have bound : j < data.size := by assumption
  refine ⟨Heap.read_write written, bound,
    (Buffer.Contents.write_of_disjoint ?_ written ?_).read bound⟩
  all_goals assumption

/-! An unknown argument tuple does not identify the destination.
A possible call under a disjunction also needs a case split. Even
a known call supplies a write only at its own entry heap. -/

example (writer : Buffer .nat) (value : Nat) (args : Env writeSignature.params)
    (_unknown : writeProgram.eval writeEntry args initial = Part.some (.ok (), finish))
    (_possible : writeProgram.eval writeEntry (writeArgs writer i value) initial =
      Part.some (.ok (), finish) ∨ finish = initial)
    (called : writeProgram.eval writeEntry (writeArgs writer i value) initial =
      Part.some (.ok (), finish)) :
    initial.write writer i value = .ok finish := by
  fail_if_success (expose_observations [_unknown] simp [write_eval_iff]; assumption)
  fail_if_success (expose_observations [_possible] simp [write_eval_iff]; assumption)
  fail_if_success expose_observations [(show Ready writer writer #[] i from ?_)]
  expose_observations [called] simp [write_eval_iff]
  fail_if_success (generalize initial = other; assumption)
  assumption

-- The store equation alone cannot supply the reader's separation proof.
example (writer reader : Buffer .nat) (value : Nat) (data : Array Nat)
    (written : initial.write writer i value = .ok finish)
    (seen : reader.Contents initial data) (ready : Ready writer reader data j) :
    reader.Contents finish data := by
  fail_if_success (clear ready; exact seen.write_of_disjoint written (by assumption))
  expose_observations [ready] simp [Ready]
  exact seen.write_of_disjoint written (by assumption)

/-! ## Using the represented index and payload

For a borrowed write, select the input and its numerical bounds together.
`+scalars` opens products, `comap` and embedding relations. It presents
natural equalities to arithmetic using definitionally equal terms from
the selected comparisons. Supply a bound on the **encoded** payload.
The array observation still refers to the input heap.

When the coordinates are variables that can be replaced, destructuring
the relation with `rfl` is often simpler.
-/

/-- Transfer the index and word bounds while keeping both sets of names. -/
theorem writeFields (writer : Buffer .nat) (data : Array Nat) (encode : Nat ↪ Nat)
    (v x w : Nat)
    (input : ((Representation.array .nat).prod
      (Representation.nat.prod (Representation.nat.comap encode))).Rel
        (data, i, v) (writer, j, x) initial)
    (bounds : i < data.size ∧ i < 2 ^ w ∧ encode v < 2 ^ w) :
    writer.Contents initial data ∧ j < data.size ∧ j < 2 ^ w ∧ x < 2 ^ w := by
  expose_observations +scalars [input, bounds] simp [Representation.array_rel]
  constructor
  · fail_if_success (generalize initial = other; assumption)
    assumption
  · omega

-- A bound on the input alone does not imply the encoded word fits.
example (encode : Nat ↪ Nat) (v x w : Nat)
    (input : (Representation.nat.comap encode).Rel v x initial)
    (_small : v < 2 ^ w) : encode v = x := by
  expose_observations +scalars [input, _small]
  fail_if_success have : v = x := by omega
  fail_if_success have : x < 2 ^ w := by omega
  assumption

-- The successor encoding can cross the word boundary.
example (v x w : Nat) (last : v + 1 = 2 ^ w)
    (input : (Representation.nat.comap ⟨Nat.succ, Nat.succ_injective⟩).Rel v x initial) :
    v ≠ x ∧ ¬ x < 2 ^ w := by
  expose_observations +scalars [input, last] simp [Function.Embedding.refl_apply]
  have : v + 1 = x := by assumption
  omega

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
