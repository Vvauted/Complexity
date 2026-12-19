/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferCells

/-!
# Passing one observed cell to another call

[Read and write rules](ComplexityDocs/Verification/CellSpec.html) ·
[Frames](ComplexityDocs/Verification/FrameRead.html)

The two handles below view `[8, 7, 9]` and `[7, 9]` inside one array.
The first call lowers the middle cell from 7 to 3. The second call
offers 7, the first call's return value, at one position of the suffix.
It returns what it reads there. Both examples use the same source
contract, with no need to choose a disjoint or an aliased version.

Use `Heap.contents_of_read` when a helper asks for a whole array.
Use `frame.read_after_cell` when the helper supplies a singleton
footprint and the new cell value. The helper need not disclose
whether it skipped the store. `Offer.cells_execute` carries this
contract and the existing instruction budget to a single compiled run.
-/

namespace ComplexityDocs.Verification.CellObservation

open Complexity.Language Complexity.Language.Examples.Offer

private def initial : Heap := ⟨#[.buffer .nat #[8, 7, 9]]⟩
private def whole : Buffer .nat := ⟨0, 0, 3⟩
private def suffix : Buffer .nat := ⟨0, 1, 2⟩

/-- Two different local indices denote one cell. The second return is
3. Treating different handles as independent would give 7. -/
example : ∃ finish, Ops.relay whole suffix 1 0 3 initial = Part.some (.ok 3, finish) ∧
    finish.read whole 1 = .ok 3 ∧ finish.read suffix 0 = .ok 3 ∧
    finish.read suffix 0 ≠ .ok 7 := by
  obtain ⟨out, finish, run, returned, first, second, _⟩ :=
    (Ops.relay_total_iff _ _).mp (relay_cells 7 7) whole suffix 1 0 3 initial ⟨rfl, rfl⟩
  change out = 3 at returned
  subst out
  refine ⟨finish, run, first, second, ?_⟩
  intro stale
  exact (by decide : (3 : Nat) ≠ 7) (Except.ok.inj (second.symm.trans stale))

/-- Equal local indices denote different cells. The second return is
9 and the second store leaves 7 in the final cell. -/
example : ∃ finish, Ops.relay whole suffix 1 1 3 initial = Part.some (.ok 9, finish) ∧
    finish.read whole 1 = .ok 3 ∧ finish.read suffix 1 = .ok 7 ∧
    finish.read whole 0 = .ok 8 := by
  obtain ⟨out, finish, run, returned, first, second, frame⟩ :=
    (Ops.relay_total_iff _ _).mp (relay_cells 7 9) whole suffix 1 1 3 initial ⟨rfl, rfl⟩
  change out = 9 at returned
  subst out
  refine ⟨finish, run, first, second, ?_⟩
  rw [frame.read_eq whole 0 (by simp [whole, suffix])]
  rfl

end ComplexityDocs.Verification.CellObservation
