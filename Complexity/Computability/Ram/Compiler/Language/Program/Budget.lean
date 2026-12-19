/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.DepthFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedBases
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionBudget

/-!
# Publish a uniform function budget for a preloaded program

A correctness proof gives a successful source execution. The registered
arguments, heap and a structural range check let us measure it at every
admitted width. The function budget supplies the instruction and nesting
proofs, including any nested calls. The public space contract counts
the entire input reservation and the active frames.

Use this path for range-preserving functions with no allocation.
The more general measured-body rules support other programs.
-/

namespace Complexity.Program

open Ram.LanguageCompiler

universe u v z
variable {α : Type u} {β : Type v} {ι : Type z} [Input α] [Output β] [RamInput α]
    {p : Complexity.Program α β} {valid : α → Prop} {post : α → β → Prop}

/-- The argument ranges supplied by the registered preloaded input,
transported through the selected function's signature. -/
theorem args_fit (p : Complexity.Program α β) {x : α} {w overhead : Nat}
    (admitted : width overhead x ≤ w) : EnvFits w (p.args x) := by
  have transport : ∀ {Γ : List Language.Ty} (same : Input.params α = Γ),
      EnvFits w (cast (congrArg Language.Env same) (Input.args x)) := by
    intro Γ same
    cases same
    exact RamInput.fits x w (width_base admitted)
  intro τ v
  exact transport (congrArg Language.Signature.params p.signature).symm v

omit [RamInput α] in
/-- A function price includes two initialization instructions that
`invocationBound` adds to a statement price. Remove them once. -/
theorem invocationBound_budget (p : Complexity.Program α β)
    (budget : FunctionBudget p.source p.fn) (enough : 2 ≤ budget.price.val) :
    p.invocationBound (budget.price.val - 2) = budget.steps := by
  unfold invocationBound FunctionBudget.steps
  rw [Nat.sub_add_cancel enough]

variable [ReservedBases α]

/-- Supply the empty-object side condition from the input layout.
The returned execution must respect the initial reservation throughout. -/
theorem DepthFootprintBound.of_input {depth cost : α → Nat} {overhead : Nat}
    (body : ∀ x, valid x → ∀ w, width overhead x ≤ w →
      ArenaReturns p.source w (RamInput.cursor x) (depth x)
        (p.source.body p.fn) ⟨p.args x, Input.heap x⟩
        (RamInput.cursor x) (RamInput.cursor x) (cost x)) :
    p.DepthFootprintBound overhead depth cost RamInput.cursor valid := by
  refine DepthFootprintBound.of_reserved ?_ body
  intro x _ w _ id obj found _
  exact ReservedBases.base x w found

/-- Apply an independent budget to the exact successful source invocation.
The structural proof covers the entry and all its possible callees.
The instruction price, body readiness and resulting depth bound all
refer to that invocation, including its actual heap accesses. -/
theorem Correct.footprint_of_ranges {overhead : Nat} (correct : p.Correct valid post)
    (budget : FunctionBudget p.source p.fn)
    (ranges : ∀ x, valid x → ∀ w, width overhead x ≤ w → RangeClosedAt w p.source p.fn) :
    p.FootprintBound budget.nesting.val overhead (fun _ => budget.price.val - 2)
      RamInput.cursor valid := by
  refine DepthFootprintBound.of_input (depth := fun _ => budget.nesting.val)
    (cost := fun _ => budget.price.val - 2) (overhead := overhead) (p := p) (valid := valid) ?_
  intro x legal w admitted
  obtain ⟨_, ⟨_, _, evaluated, _⟩, _⟩ := correct x legal
  obtain ⟨_, execution, _⟩ := Language.Program.eval_eq_ok_iff.mp evaluated
  have base := width_base admitted
  have positive := ArrayFunction.width_pos base
  exact budget.measured_of_exec_covered positive (ranges x legal w admitted)
    (p.args_fit admitted) (RamInput.arena x w base).heapRep.heapFits execution _ _

/-- An entry certificate at every positive width needs no extra width allowance. -/
theorem Correct.covered_footprint (correct : p.Correct valid post)
    (budget : FunctionBudget p.source p.fn)
    (ranges : ∀ w, 0 < w → RangeClosedAt w p.source p.fn := by
      intro w positive
      ram_source_ranges_at) :
    p.FootprintBound budget.nesting.val 0 (fun _ => budget.price.val - 2)
      RamInput.cursor valid :=
  correct.footprint_of_ranges budget fun _ _ _ admitted =>
    ranges _ (ArrayFunction.width_pos (width_base admitted))

/-- Reuse a full-table certificate for all positive widths. -/
theorem Correct.budget_footprint (correct : p.Correct valid post)
    (budget : FunctionBudget p.source p.fn)
    (ranges : ∀ w, 0 < w → ∀ fn, RangePreserving w (p.source.body fn) := by
      intro w positive
      ram_source_ranges) :
    p.FootprintBound budget.nesting.val 0 (fun _ => budget.price.val - 2)
      RamInput.cursor valid :=
  correct.covered_footprint budget fun w positive => .of_all (ranges w positive)

omit [ReservedBases α] in
/-- On already parsed inputs a uniform function price leaves only the
comparison of the registered input reservation with the space scale. -/
theorem TimeSpaceOParsed.of_budget_footprint {space : α → Nat} {overhead : Nat}
    (budget : FunctionBudget p.source p.fn)
    (body : p.FootprintBound budget.nesting.val overhead (fun _ => budget.price.val - 2)
      RamInput.cursor valid)
    (storage : ∃ a b : Nat, ∀ x, valid x → RamInput.cursor x ≤ a * space x + b) :
    p.TimeSpaceOParsed some valid (fun _ => 1) space := by
  refine TimeSpaceOParsed.of_footprint body ?_ ⟨0, budget.price.val - 2, ?_⟩ ?_
  · rintro _ _ ⟨⟩ ok
    exact ok
  · exact fun _ _ _ _ => Nat.le_add_left _ _
  · obtain ⟨a, b, bound⟩ := storage
    refine ⟨a, b, ?_⟩
    rintro _ _ ⟨⟩ ok
    exact bound _ ok

/-- Cover the entry and its callees uniformly in all positive widths. -/
theorem TimeSpaceOParsed.of_coveredBudget {space : α → Nat}
    (correct : p.Correct valid post) (budget : FunctionBudget p.source p.fn)
    (storage : ∃ a b : Nat, ∀ x, valid x → RamInput.cursor x ≤ a * space x + b)
    (ranges : ∀ w, 0 < w → RangeClosedAt w p.source p.fn := by
      intro w positive
      ram_source_ranges_at) :
    p.TimeSpaceOParsed some valid (fun _ => 1) space :=
  TimeSpaceOParsed.of_budget_footprint budget (correct.covered_footprint budget ranges) storage

/-- Publish the same bound when every slot preserves word ranges. -/
theorem TimeSpaceOParsed.of_functionBudget {space : α → Nat}
    (correct : p.Correct valid post) (budget : FunctionBudget p.source p.fn)
    (storage : ∃ a b : Nat, ∀ x, valid x → RamInput.cursor x ≤ a * space x + b)
    (ranges : ∀ w, 0 < w → ∀ fn, RangePreserving w (p.source.body fn) := by
      intro w positive
      ram_source_ranges) :
    p.TimeSpaceOParsed some valid (fun _ => 1) space :=
  TimeSpaceOParsed.of_coveredBudget correct budget storage
    fun w positive => .of_all (ranges w positive)

end Complexity.Program
