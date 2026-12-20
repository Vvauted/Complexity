import Complexity.Analysis.Reservation
import Complexity.Computability.Ram.Compiler.Language.Arena.Series

/-!
# Admission of preloaded arena schedules

Derive schedule legality from request facts and local model transitions.
Reservations supply entry headroom only. Executing the admitted calls requires
separate evidence for the program and its actual arena states.
-/

namespace Ram.LanguageCompiler.ArenaSeries.Legal

open Complexity Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Model Request : Type} {plan : ArenaSeries program Model Request}
variable {m : Model} {rs : List Request} {allowed : Model → Request → Prop}
variable {P : Request → Prop} {inv : Model → Prop}

/-- Lift a local admission and invariant proof through all scheduled model changes. -/
theorem of_invariant (hreq : ∀ r ∈ rs, P r) (hinit : inv m)
    (step : ∀ s r, inv s → P r → allowed s r ∧ inv (plan.next s r)) :
    plan.Legal allowed m rs := by
  induction rs generalizing m with
  | nil => exact True.intro
  | cons r rs ih =>
    obtain ⟨hadmit, hnext⟩ := step m r hinit (hreq r List.mem_cons_self)
    exact ⟨hadmit, ih (fun x hx => hreq x (List.mem_cons_of_mem _ hx)) hnext⟩

/-- A model-independent admission test needs only pointwise request facts. -/
theorem of_mem (hreq : ∀ r ∈ rs, P r) : plan.Legal (fun _ r => P r) m rs :=
  of_invariant (inv := fun _ => True) hreq trivial fun _ _ _ hr => ⟨hr, trivial⟩

/-- A single peak check supplies each local entry bound. Only retained growth
shifts the suffix, so temporary reservations can be reused. The local proof
still establishes admission, invariant preservation and the growth estimate. -/
theorem of_reservation {used : Model → Nat} {cost : Request → Reservation} {limit : Nat}
    (hreq : ∀ r ∈ rs, P r) (hinit : inv m)
    (hcap : used m + (Reservation.summarize cost rs).peak ≤ limit)
    (step : ∀ s r, inv s → P r → used s + (cost r).peak ≤ limit →
      allowed s r ∧ inv (plan.next s r) ∧ used (plan.next s r) ≤ used s + (cost r).retained) :
    plan.Legal allowed m rs := by
  induction rs generalizing m with
  | nil => exact True.intro
  | cons r rs ih =>
    rw [Reservation.summarize_cons, Reservation.thenDo_peak_le_iff] at hcap
    obtain ⟨hadmit, hnext, hgrowth⟩ := step m r hinit (hreq r List.mem_cons_self) hcap.1
    exact ⟨hadmit, ih (fun x hx => hreq x (List.mem_cons_of_mem _ hx)) hnext
      ((Nat.add_le_add_right hgrowth _).trans hcap.2)⟩

end Ram.LanguageCompiler.ArenaSeries.Legal
