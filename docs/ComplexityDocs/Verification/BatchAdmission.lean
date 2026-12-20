import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Admission

/-!
# Can a batch share temporary space?

Three units are already in use out of ten. Borrow seven, release them,
keep four, borrow three and finally keep two. Each borrow reaches ten.
Moving the first borrow past the first permanent allocation needs fourteen.

This guide proves **admission only**. We use reservations as requests and a
natural number as the model. Supply an existing typed plan whose model grows
by exactly the retained amount. No machine price is assigned here.
-/

namespace ComplexityDocs.BatchAdmission

open Complexity Complexity.Reservation Ram.LanguageCompiler

/-- Borrow before retaining. -/
def early := [scratch 7, keep 4, scratch 3, keep 2]

/-- The same requests with the first two exchanged. -/
def late := [keep 4, scratch 7, scratch 3, keep 2]

/-! `peak` is additional demand. Add the initial use exactly once. -/

example : 3 + (summarize id early).peak = 10 := by decide
example : 3 + (summarize id late).peak = 14 := by decide

/-- Require the original three units, a nonempty request and room at entry. -/
def allowed (used : Nat) (r : Reservation) : Prop :=
  3 ≤ used ∧ 0 < r.peak ∧ used + r.peak ≤ 10

variable {signatures : List Complexity.Language.Signature}
  {program : Complexity.Language.Program signatures}
  (plan : ArenaSeries program Nat Reservation)
  (advance : ∀ s r, plan.next s r = s + r.retained)

include advance

/-- One local proof works for every batch meeting the two input checks. -/
theorem admit (rs : List Reservation) (positive : ∀ r ∈ rs, 0 < r.peak)
    (room : 3 + (summarize id rs).peak ≤ 10) : plan.Legal allowed 3 rs := by
  apply ArenaSeries.Legal.of_reservation (used := id) (inv := fun s => 3 ≤ s)
    positive (Nat.le_refl 3) room
  intro s r base pos fits
  rw [advance]
  exact ⟨⟨base, pos, fits⟩, Nat.le_trans base (Nat.le_add_right _ _), Nat.le_refl _⟩

/-- Check request facts separately from the batch peak. -/
theorem early_legal : plan.Legal allowed 3 early := by
  apply admit plan advance
  · simp [early, scratch, keep]
  · decide

/-!
A failed upper bound alone would be inconclusive. Here the second request
violates the entry test itself. `finish` folds the model even on illegal lists.
-/

/-- The final measure fits even though the batch cannot be admitted. -/
theorem late_rejected : plan.finish 3 late = 9 ∧ ¬ plan.Legal allowed 3 late := by
  simp [late, ArenaSeries.Legal, allowed, advance, keep, scratch]

/-!
To obtain an `ArenaSeries.Run`, separately justify calls from actual session
states and propagate the relation between those states and this model.
Admission alone gives no execution, word safety, step count or address bound.
-/

end ComplexityDocs.BatchAdmission
