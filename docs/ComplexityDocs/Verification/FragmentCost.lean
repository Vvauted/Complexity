/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.LocalsTactic

/-!
# Inferring a guard or body cost

[Loop budgets](ComplexityDocs/Verification/LoopBudgets.html) ·
[Verification](ComplexityDocs/Verification.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost`.
The loop adds two until the total reaches or passes the input. Its guard
and body each have a uniform bound, even though the number of visits varies.
-/

namespace ComplexityDocs.Verification.FragmentCost

open Complexity.Language Ram.LanguageCompiler

source_program Pairs where
  def roundUp (n : Nat) : Nat := do
    let mut total := 0
    while total < n do
      total := total + 2
    return total

open Pairs.roundUp_loop1

private def testCost := fragment_cost% Pairs.program Guard
private def workCost := fragment_cost% Pairs.program Body

/-!
`fragment_cost%` uses `ram_source_arena_cost` to prove a
`FragmentCost program stmt`. Use `.val` for the statement's core steps
and `.with_bound` to attach the inequality to a measurement. The remaining
proof establishes the update and shows that the addition fits.
-/

example (w limit depth cursor total n : Nat) (heap : Heap) (room : total + 2 < 2 ^ w) :
    ArenaMeasured Pairs.program w limit depth Body
      (fun after control finalCursor steps =>
        (control = .normal ∧ View after.locals = (total + 2, n, ()) ∧
          after.heap = heap ∧ finalCursor = cursor) ∧ steps ≤ workCost.val)
      ⟨View.symm (total, n, ()), heap⟩ cursor := by
  refine workCost.with_bound ?_
  ram_source_locals Pairs.roundUp_loop1
  ram_source_arena_step
  all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | omega

/-!
The guard certificate covers every width, heap limit, call depth and
entry state, including the final false test. Inference stops at the
loop itself. Use a counted loop rule to combine the two bounds with
the number of visits.
-/

example (w limit depth : Nat) :
    ∀ entry, StmtArenaCostBound Pairs.program w limit depth Guard entry testCost.val :=
  testCost.property w limit depth

#guard_msgs (drop info) in
#check_failure fragment_cost% Pairs.program Code

/-!
Reads, slices and writes have uniform machine charges. These certificates
alone do not justify a single memory access. A caller still needs source
safety and finite-word readiness. The interactive `ram_source_arena_cost`
keeps its earlier stopping points for custom buffer rules.
-/

section
variable {signatures : List Signature} {Γ : List Ty} (program : Program signatures)

example (xs : Atom Γ (.buffer .nat)) (i : Atom Γ .nat) :
    FragmentCost program (.read xs i (.ret (.var .here)) : Stmt signatures Γ .nat) :=
  fragment_cost% program (.read xs i (.ret (.var .here)) : Stmt signatures Γ .nat)

example (xs : Atom Γ (.buffer .nat)) (i v : Atom Γ .nat) :
    FragmentCost program (.write xs i v : Stmt signatures Γ .unit) :=
  fragment_cost% program (.write xs i v : Stmt signatures Γ .unit)

example (xs : Atom Γ (.buffer .nat)) (i n : Atom Γ .nat) :
    FragmentCost program (.slice xs i n .skip : Stmt signatures Γ .unit) :=
  fragment_cost% program (.slice xs i n .skip : Stmt signatures Γ .unit)

end

end ComplexityDocs.Verification.FragmentCost
