/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Loop
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counted loops with a different cost at each index

An outer loop can use an inner loop's proved bound at the current index.
The guard at the stopping index runs even when the range is empty. The
source invariant can depend on the heap and allocation cursor. Normal
rounds advance by one. For early returns use `ArenaMeasured.while_wellFounded`.
-/

namespace Ram.LanguageCompiler

namespace StmtCostBound

/-- Cost of normal rounds on the half-open interval and the final false
guard. The control charges are those of the measured loop rules. -/
def whileSumBound (test work : Nat → Nat) (start stop : Nat) : Nat :=
  (∑ i ∈ Finset.Ico start stop, (test i + work i + 10)) + test stop + 11

variable (test work : Nat → Nat) {start stop : Nat}

/-- A zero-trip loop still evaluates the guard. -/
@[simp] theorem whileSumBound_self (stop : Nat) :
    whileSumBound test work stop stop = test stop + 11 := by
  simp [whileSumBound]

/-- Expose a single paid round without changing either endpoint cost. -/
theorem whileSumBound_step (active : start < stop) :
    whileSumBound test work start stop =
      test start + work start + whileSumBound test work (start + 1) stop + 10 := by
  unfold whileSumBound
  rw [Finset.sum_eq_sum_Ico_succ_bot active]
  omega

/-- The uniform case recovers the existing counted-loop budget exactly. -/
theorem whileSumBound_const (guard body start stop : Nat) :
    whileSumBound (fun _ => guard) (fun _ => body) start stop =
      whileLinearBound guard body (stop - start) := by
  simp [whileSumBound, whileLinearBound, Nat.mul_comm]
  rfl

/-- Replacing a varying cost by a majorant only needs comparisons for
actually visited indices. The guard's domain includes the exit index. -/
theorem whileSumBound_mono {test' work' : Nat → Nat} (within : start ≤ stop)
    (tests : ∀ i, start ≤ i → i ≤ stop → test i ≤ test' i)
    (rounds : ∀ i, start ≤ i → i < stop → work i ≤ work' i) :
    whileSumBound test work start stop ≤ whileSumBound test' work' start stop := by
  unfold whileSumBound
  refine Nat.add_le_add_right (Nat.add_le_add (Finset.sum_le_sum ?_) (tests stop within le_rfl)) _
  intro i hi
  obtain ⟨lo, lt⟩ := Finset.mem_Ico.mp hi
  exact Nat.add_le_add_right (Nat.add_le_add (tests i lo lt.le) (rounds i lo lt)) _

/-- A triangular traversal. The inner work can be any proven affine
majorant of the outer index. The constant term pays for the last test. -/
theorem whileSumBound_quadratic {g a b : Nat}
    (tests : ∀ i, i ≤ stop → test i ≤ g)
    (rounds : ∀ i, i < stop → work i ≤ a * i + b) :
    whileSumBound test work 0 stop ≤
      a * stop ^ 2 + (g + b + 10) * stop + g + 11 := by
  apply le_trans (whileSumBound_mono test work
    (test' := fun _ => g) (work' := fun _ => a * stop + b)
    (Nat.zero_le stop) (fun i _ hi => tests i hi)
    (fun i _ hi => (rounds i hi).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left a hi.le) _)))
  rw [whileSumBound_const, whileLinearBound, Nat.sub_zero]
  simp only [Nat.add_mul, Nat.mul_assoc, sq]
  omega

end StmtCostBound

namespace ArenaMeasured

open Complexity.Language StmtCostBound

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w heapLimit depth : Nat} {Γ : List Ty} {result : Ty}
variable {guard : Complexity.Language.Stmt signatures Γ .bool}
variable {body : Complexity.Language.Stmt signatures Γ result}
variable {entry : Complexity.Language.State Γ} {cursor : Nat}

/-- Compose guard and body proofs with index-dependent bounds. Both transfer
the actual heap and cursor to the next fragment. Control flow is justified
by the measured observations, including at the last guard. -/
theorem while_count_sum {Locals : Type} (view : Env Γ ≃ Locals) (stop : Nat)
    (invariant : Nat → Locals → Heap → Nat → Prop)
    (test work : Nat → Nat)
    (guardMeasured : ∀ i locals heap start, i ≤ stop → invariant i locals heap start →
      ArenaMeasured program w heapLimit depth guard
        (fun after control finalCursor steps =>
          (control = .returned (decide (i < stop)) ∧
            invariant i (view after.locals) after.heap finalCursor) ∧ steps ≤ test i)
        ⟨view.symm locals, heap⟩ start)
    (bodyMeasured : ∀ i locals heap start, i < stop → invariant i locals heap start →
      ArenaMeasured program w heapLimit depth body
        (fun after control finalCursor steps =>
          (control = .normal ∧ invariant (i + 1) (view after.locals) after.heap finalCursor) ∧
            steps ≤ work i)
        ⟨view.symm locals, heap⟩ start)
    {index : Nat} (inside : index ≤ stop)
    (initial : invariant index (view entry.locals) entry.heap cursor) :
    ArenaMeasured program w heapLimit depth (.while guard body)
      (fun finish control finalCursor steps =>
        (control = .normal ∧ invariant stop (view finish.locals) finish.heap finalCursor) ∧
          steps ≤ whileSumBound test work index stop)
      entry cursor := by
  refine while_wellFounded (measure (fun i => stop - i)).wf
    (fun i state start => i ≤ stop ∧ invariant i (view state.locals) state.heap start)
    (fun i => whileSumBound test work i stop)
    (fun state control start =>
      control = .normal ∧ invariant stop (view state.locals) state.heap start)
    ?_ (index := index) ⟨inside, initial⟩
  rintro i current start ⟨within, valid⟩
  have checked := guardMeasured i (view current.locals) current.heap start within valid
  simp only [Equiv.symm_apply_apply] at checked
  refine checked.mono_post ?_
  rintro after _ afterCursor guardSteps ⟨⟨rfl, guarded⟩, guardCost⟩
  refine ⟨decide (i < stop), rfl, ?_⟩
  split
  · rename_i active
    have lt := of_decide_eq_true active
    have run := bodyMeasured i (view after.locals) after.heap afterCursor lt guarded
    simp only [Equiv.symm_apply_apply] at run
    refine run.mono_post ?_
    rintro finish _ finalCursor bodySteps ⟨⟨rfl, advanced⟩, bodyCost⟩
    refine ⟨i + 1, ⟨lt, advanced⟩, show stop - (i + 1) < stop - i by omega, ?_⟩
    dsimp only
    rw [whileSumBound_step test work lt]
    omega
  · rename_i stopped
    have same : i = stop := Nat.le_antisymm within (by simpa using stopped)
    subst i
    dsimp only
    rw [whileSumBound_self]
    exact ⟨⟨rfl, guarded⟩, Nat.add_le_add_right guardCost 11⟩

end ArenaMeasured
end Ram.LanguageCompiler
