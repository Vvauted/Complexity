/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Amortized
import Mathlib.Data.Real.Basic

/-!
# Paying for consecutive calls with a potential

[Verification](ComplexityDocs/Verification.html) ·
[Amortized sums](##Complexity.Analysis.Amortized)

At each boundary, prove that the actual steps plus the next credit fit
within the charge plus the current credit. The sum counts each complete
preloaded call once, including its call, return and halt instructions.
Host scheduling and loading the initial data are outside this boundary.

The examples take an existing `CallSeries.History`. Constructing it requires
the actual executions and their postconditions. With zero calls, the credit
carries over without any per-call proof.
-/

namespace ComplexityDocs.Verification.SeriesPotential

open Complexity.Language Ram.LanguageCompiler Finset

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {α : Type} {w limit : Nat} {placement : Nat → Ram.Word w}
    {count : Nat} {initial : α} {heap : Heap} {entry : Ram.Source.State w}
    {plan : CallSeries program fn α}

example (history : plan.History limit placement 0 initial heap entry)
    (credit : α → Nat) (charge : Nat) :
    (∑ i ∈ range 0, history.steps i) + credit (history.models 0) ≤ credit initial := by
  simpa only [Nat.zero_mul, Nat.zero_add] using
    history.sum_steps_add_potential_le_mul credit charge (fun _ hi => (Nat.not_lt_zero _ hi).elim)

/-!
## Saving on one call and spending on the next

A Boolean model records whether a reserve is full. The postcondition
requires the mode to flip and gives a separate bound on the actual count.
Starting in mode `false`, three calls take the credit through `2, 5, 2, 5`.
The two instruction bounds differ by six steps.
Charging `base + 3` per call covers both cases.
-/

private def alternating (args : Nat → Bool → Env signatures[fn].params)
    (valid : Bool → Heap → Prop) (base : Nat) : CallSeries program fn Bool where
  args := args
  valid := valid
  post := fun _ full _ _ next _ steps =>
    next = !full ∧ steps ≤ if full then base + 6 else base

private def reserve (full : Bool) : Nat := if full then 5 else 2

example (args : Nat → Bool → Env signatures[fn].params) (valid : Bool → Heap → Prop)
    (base : Nat) (history : (alternating (program := program) (fn := fn) args valid base).History
      limit placement 3 false heap entry) :
    (∑ i ∈ range 3, history.steps i) + 5 ≤ 3 * (base + 3) + 2 := by
  have paid := history.sum_steps_add_potential_le_mul reserve (base + 3) fun i hi => by
    obtain ⟨flip, bound⟩ := history.post i hi
    rw [flip]
    cases h : history.models i <;> simp [reserve, h] at bound ⊢ <;> omega
  rw [(history.post 2 (by decide)).1, (history.post 1 (by decide)).1,
    (history.post 0 (by decide)).1, history.initial_model] at paid
  exact paid

/-!
## Varying charges and real credits

`steps_eq` transports a local estimate on the selected runner result.
The conclusion casts the total once and keeps the final potential.
For other additive units use `map_sum_steps_add_potential_le`.
-/

example (history : plan.History limit placement count initial heap entry)
    (credit : α → ℝ) (charge : Nat → ℝ)
    (paid : ∀ i hi, ((history.call i hi).result.steps : ℝ) + credit (history.models (i + 1)) ≤
      charge i + credit (history.models i)) :
    ((∑ i ∈ range count, history.steps i : Nat) : ℝ) + credit (history.models count) ≤
      (∑ i ∈ range count, charge i) + credit initial := by
  fail_if_success solve
    | clear paid
      apply history.sum_steps_add_potential_le credit charge
      all_goals assumption
  apply history.sum_steps_add_potential_le credit charge
  intro i hi
  rw [← history.steps_eq i hi]
  exact paid i hi

/-!
## Why the local inequality matters

A zero charge with zero credit cannot pay for even one call.
The runner counts at least its halt instruction.
-/

example (history : plan.History limit placement 1 initial heap entry) :
    ¬ (∀ i, i < 1 → history.steps i + 0 ≤ 0 + 0) := by
  intro free
  have total := history.sum_steps_add_potential_le_mul (fun _ => 0) 0 free
  simp only [sum_range_one, ← history.steps_eq 0 (by decide),
    (history.call 0 (by decide)).steps_eq] at total
  omega

end ComplexityDocs.Verification.SeriesPotential
