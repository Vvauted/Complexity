/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Series

/-!
# Composing local bounds for preloaded arena calls

A local contract supplies an actual call and preserves the invariant at its returned
state. Charges follow the mathematical schedule. Potential and frame bounds appear
only in the proof of the resource estimate.
-/

namespace Ram.LanguageCompiler.ArenaSeries

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Model Request : Type} (plan : ArenaSeries program Model Request)

/-- Charge each request at the model immediately before its call. -/
def charges (charge : Model → Request → Nat) : Model → List Request → Nat
  | _, [] => 0
  | m, r :: rs => charge m r + charges charge (plan.next m r) rs

/-- A constant per-call allowance gives a linear bound, including the empty schedule. -/
@[simp] theorem charges_const (n : Nat) (m : Model) (rs : List Request) :
    plan.charges (fun _ _ => n) m rs = rs.length * n := by
  induction rs generalizing m with
  | nil => simp [charges]
  | cons r rs ih => simp [charges, ih, Nat.add_mul, Nat.add_comm]

variable {w limit : Nat} {allowed : Model → Request → Prop}
variable {inv : Model → Session.State w limit → Prop} {cap : Nat}
variable {m : Model} {current : Session.State w limit} {rs : List Request}

/-- Chain admissible calls, retaining the potential at the reached model and
bounding the maximum number of admitted frames across the same run. -/
theorem run_amortized (potential : Model → Nat) (charge : Model → Request → Nat)
    (step : ∀ m r s, inv m s → allowed m r →
      ∃ call : plan.Call m r s, inv (plan.next m r) call.next ∧
        call.outcome.result.steps + potential (plan.next m r) ≤ potential m + charge m r ∧
        call.depth + 1 ≤ cap)
    (initial : inv m current) (legal : plan.Legal allowed m rs) :
    ∃ final steps accesses frames, plan.Run m current rs final steps accesses frames ∧
      inv (plan.finish m rs) final ∧
      steps + potential (plan.finish m rs) ≤ potential m + plan.charges charge m rs ∧
      frames ≤ cap := by
  induction rs generalizing m current with
  | nil => exact ⟨_, _, _, _, .nil m current, initial, by simp [charges], Nat.zero_le _⟩
  | cons r rs ih =>
    obtain ⟨ok, tail⟩ := legal
    obtain ⟨call, nextInv, cost, depth⟩ := step m r current initial ok
    obtain ⟨final, steps, accesses, frames, rest, done, bound, peak⟩ := ih nextInv tail
    refine ⟨_, _, _, _, .cons call rest, done, ?_, max_le depth peak⟩
    rw [finish_cons, charges]
    omega

/-- Compose ordinary per-call bounds without supplying a potential. -/
theorem run_bound (charge : Model → Request → Nat)
    (step : ∀ m r s, inv m s → allowed m r →
      ∃ call : plan.Call m r s, inv (plan.next m r) call.next ∧
        call.outcome.result.steps ≤ charge m r ∧ call.depth + 1 ≤ cap)
    (initial : inv m current) (legal : plan.Legal allowed m rs) :
    ∃ final steps accesses frames, plan.Run m current rs final steps accesses frames ∧
      inv (plan.finish m rs) final ∧ steps ≤ plan.charges charge m rs ∧ frames ≤ cap := by
  simpa only [Nat.add_zero, Nat.zero_add] using
    plan.run_amortized (cap := cap) (fun _ => 0) charge
      (by simpa only [Nat.add_zero, Nat.zero_add] using step) initial legal

end Ram.LanguageCompiler.ArenaSeries
