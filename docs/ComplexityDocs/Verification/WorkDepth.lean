import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic

/-!
# Work and internal call depth for a decimal encoder

Below ten, return a single character code. Otherwise pack the tens and
units codes into one word. The two calls execute in sequence. Both add
work, but their frames are never needed simultaneously.

For inputs below 100, `packPair.cost` and `packPair.depth` recover the
separate bounds proved by `packCost` and `packDepth`. The caller's
wrapper adds two units of work and no internal frame. Give the step
both leaf certificates on the long arm. The explicit lower bound on
`n` lets each traversal use the second leaf's domain directly.

These bounds concern successful realized executions. They do not establish
termination, a sufficient word width or a bound on heap storage.
-/

namespace ComplexityDocs.WorkDepth

open Complexity.Language Ram.LanguageCompiler

source_program Decimal where
  def tensCode (n : Nat) : Nat := do
    if n < 100 then
      return n / 10 + 48
    else
      return (n / 10) % 10 + 48

  def unitsCode (n : Nat) : Nat := do
    if n < 10 then
      return n + 48
    else
      return n % 10 + 48

  def pack (n : Nat) : Nat := do
    if n < 10 then
      return n + 48
    else
      let high ← tensCode n
      let low ← unitsCode n
      return high * 256 + low

open Decimal

private theorem tensCost : FunctionCostBound program tensCodeId
    (fun a _ => (a.get .here : Nat) < 100) (fun _ _ => 21) := by
  ram_source_cost (n)

private theorem tensDepth : FunctionDepthBound program tensCodeId
    (fun a _ => (a.get .here : Nat) < 100) (fun _ _ => 0) := by
  ram_source_depth_intro (n)
  intro heap small
  ram_source_depth_step

private theorem unitsCost : FunctionCostBound program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 20) := by
  ram_source_cost (n)
  all_goals omega

private theorem unitsDepth : FunctionDepthBound program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 0) := by
  ram_source_depth_intro (n)
  intro heap large
  have digit : ¬ n < 10 := Nat.not_lt.mpr large
  ram_source_depth_step

/-- Two calls followed by multiplication, addition and return. The outer
comparison costs four and taking the false branch costs two. -/
private def twoDigits : Nat :=
  4 + (callCost program tensCodeId 21 + (callCost program unitsCodeId 20 + 12)) + 2

private theorem packCost : FunctionCostBound program packId
    (fun a _ => (a.get .here : Nat) < 100)
    (fun a _ => (if (a.get .here : Nat) < 10 then 15 else twoDigits) + 2) := by
  ram_source_cost_intro (n)
  intro heap small
  by_cases digit : n < 10 <;> apply StmtCostBound.mono
  · ram_source_cost_step
  · simp [digit, primCodeSize]
  · ram_source_cost_step using [tensCost, unitsCost]
    all_goals omega
  · simp [digit, twoDigits, primCodeSize, fieldCount, Nat.add_assoc]

private theorem packDepth : FunctionDepthBound program packId
    (fun a _ => (a.get .here : Nat) < 100)
    (fun a _ => if (a.get .here : Nat) < 10 then 0 else 1) := by
  ram_source_depth_intro (n)
  intro heap small
  by_cases digit : n < 10 <;> apply StmtDepthBound.mono
  · ram_source_depth_step
  · simp [digit]
  · ram_source_depth_step using [tensDepth, unitsDepth]
    all_goals omega
  · simp [digit]

/-- Give both projections the same function and domain. -/
private theorem tensPair : FunctionWorkDepth program tensCodeId
    (fun a _ => (a.get .here : Nat) < 100) (fun _ _ => 21) (fun _ _ => 0) :=
  ⟨tensCost, tensDepth⟩

private theorem unitsPair : FunctionWorkDepth program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 20) (fun _ _ => 0) :=
  ⟨unitsCost, unitsDepth⟩

/-- Split once on the number of digits. The final two comparisons in
each branch check work first, then simultaneous internal call depth. -/
private theorem packPair : FunctionWorkDepth program packId
    (fun a _ => (a.get .here : Nat) < 100)
    (fun a _ => (if (a.get .here : Nat) < 10 then 15 else twoDigits) + 2)
    (fun a _ => if (a.get .here : Nat) < 10 then 0 else 1) := by
  ram_source_bounds_intro (n)
  intro heap small
  by_cases digit : n < 10
  · ram_source_bounds_step
    · simp [digit, primCodeSize]
      exact Nat.le_refl _
    · simp [digit]
  · have large : 10 ≤ n := Nat.le_of_not_gt digit
    ram_source_bounds_step using [tensPair, unitsPair]
    · simp [digit, twoDigits, primCodeSize, Nat.add_assoc]
      exact Nat.le_refl _
    · simp [digit]

-- Keep the slot and numbers fixed. A depth proof on one-digit inputs
-- cannot be paired directly with work on inputs of at least ten.
private theorem checkDomain : FunctionWorkDepth program unitsCodeId
    (fun a _ => 10 ≤ (a.get .here : Nat)) (fun _ _ => 20) (fun _ _ => 0) := by
  have other : FunctionDepthBound program unitsCodeId
      (fun a _ => (a.get .here : Nat) < 10) (fun _ _ => 0) := by
    ram_source_depth_intro (n)
    intro heap digit
    ram_source_depth_step
  fail_if_success exact ⟨unitsCost, other⟩
  fail_if_success exact ⟨unitsCost, tensDepth⟩
  fail_if_success exact ⟨unitsCost, by assumption⟩
  exact ⟨unitsCost, unitsDepth⟩

-- Compare with the same inferred charges on the two-call path. Each
-- shortfall is checked independently before supplying the full bound.
private theorem checkLimits : FunctionWorkDepth program packId
    (fun a _ => 10 ≤ (a.get .here : Nat) ∧ (a.get .here : Nat) < 100)
    (fun _ _ => twoDigits + 2) (fun _ _ => 1) := by
  ram_source_bounds_intro (n)
  rintro heap ⟨large, small⟩
  have digit : ¬ n < 10 := Nat.not_lt.mpr large
  fail_if_success ram_source_bounds_step using [tensPair, unitsCost]
  ram_source_bounds_step using [tensPair, unitsPair]
  · change 4 + (callCost program tensCodeId 21 + (callCost program unitsCodeId 20 + 12) + 2)
      ≤ twoDigits
    have short : ¬ 4 + (callCost program tensCodeId 21 +
        (callCost program unitsCodeId 20 + 12) + 2) ≤ twoDigits - 1 := by
      unfold twoDigits
      omega
    fail_if_success exact Nat.le_trans (by omega) (Nat.sub_le twoDigits 1)
    unfold twoDigits
    omega
  · change 1 ≤ 1
    have shallow : ¬ 1 ≤ (0 : Nat) := by decide
    fail_if_success exact Nat.le_trans (by decide) (Nat.zero_le 1)
    exact Nat.le_refl _

end ComplexityDocs.WorkDepth
