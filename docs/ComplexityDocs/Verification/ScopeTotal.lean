/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# Measuring a scratch scope

Apply `ArenaMeasured.scope_of_total total` to a measured scope. The body
receives the source proof before release. Its measured post observes the
current heap restricted to the original object count, so writes to old
objects survive. The final cursor is the entry cursor on either exit.
-/

namespace ComplexityDocs.Verification.ScopeTotal

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
  {Γ : List Ty} {entry : State Γ} {w limit depth cursor n : Nat}

/-!
## Normal exit after initialization

This scratch array is the only heap change. Prove restoration once in
the source theorem, independently of word width and available space.
-/

private def scratch (n : Nat) : Stmt signatures Γ .nat :=
  .scope (.alloc (kind := .nat) (.nat n) (.nat 0) .skip)

private theorem scratch_total (rooted : entry.locals.Rooted entry.heap) :
    TotalWP program (scratch n) (fun s => s.heap = entry.heap) (fun _ _ => False) entry := by
  apply TotalWP.scope
  apply (TotalWP.alloc_iff _ _ _).mpr
  exact TotalWP.skip_iff.mpr ⟨⟨rooted, trivial⟩, Heap.take_alloc_self (τ := .nat) _ n 0⟩

example (rooted : entry.locals.Rooted entry.heap) (capacity : cursor + n ≤ limit) :
    ArenaMeasured program w limit depth (scratch n)
      (fun s control last steps => s.heap = entry.heap ∧ control = .normal ∧
        last = cursor ∧ steps = 14 * n + 24) entry cursor := by
  have total := scratch_total (n := n) (program := program) rooted
  ram_source_arena_walk using total as exitFact

/-!
Releasing the array cannot justify exceeding the limit during initialization.
Even a vacuous measured postcondition is impossible with insufficient space.
-/

example (short : limit < cursor + n) :
    ¬ ArenaMeasured program w limit depth (scratch n)
      (fun _ _ _ _ => True) entry cursor := by
  rintro ⟨_, _, _, _, _, ready, _⟩
  cases ready with
  | scope body =>
    cases body with
    | alloc _ capacity _ => exact Nat.not_le_of_gt short capacity

/-!
## Direct return

Returning a word costs four core instructions. Release still adds six.
The source post supplies the released heap equality, while the word
range is a separate requirement for the return instruction.
-/

example (rooted : entry.locals.Rooted entry.heap) (fits : n < 2 ^ w) :
    ArenaMeasured program w limit depth (.scope (.ret (.nat n)))
      (fun s control last steps => s.heap = entry.heap ∧ control = .returned n ∧
        last = cursor ∧ steps = 10) entry cursor := by
  have total : TotalWP program (.scope (.ret (.nat n))) (fun _ => False)
      (fun _ s => s.heap = entry.heap) entry := by
    apply TotalWP.scope
    exact (TotalWP.ret_iff _).mpr ⟨⟨rooted, trivial⟩, Heap.take_self _⟩
  refine ArenaMeasured.scope_of_total total fun child => ?_
  apply ArenaMeasured.of_totalWP_post child
  exact ArenaMeasured.ret fits fun property => ⟨property.2, rfl, rfl, rfl⟩

end ComplexityDocs.Verification.ScopeTotal
