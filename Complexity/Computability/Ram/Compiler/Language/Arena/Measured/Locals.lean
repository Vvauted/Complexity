/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Sum

/-!
# Counted loops with locals determined by the index

`ArenaMeasured.while_count_locals` specializes `ArenaMeasured.while_count_sum`
to a fixed arena cursor and a family of local tuples. Each fragment runs on
an arbitrary heap. `ArenaMeasured.continue_locals` resumes from the actual
final heap with the known locals, cursor and bound on the measured steps.
-/

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language StmtCostBound

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w heapLimit depth : Nat} {Γ : List Ty} {result : Ty}
variable {Locals : Type} {cursor : Nat}

/-- Measure the rounds from `index` up to `stop`. The guard preserves the
locals and the body advances them by one index. Both preserve the cursor.
Only the guard runs at `stop`, including when `index = stop`. Use
`while_count_sum` when a round needs a heap invariant or a changing cursor. -/
theorem while_count_locals
    {guard : Complexity.Language.Stmt signatures Γ .bool}
    {body : Complexity.Language.Stmt signatures Γ result}
    {heap : Heap} {index : Nat}
    (view : Env Γ ≃ Locals) (stop : Nat) (locals : Nat → Locals)
    (test work : Nat → Nat)
    (guardMeasured : ∀ i heap, index ≤ i → i ≤ stop →
      ArenaMeasured program w heapLimit depth guard
        (fun after control finalCursor steps =>
          (control = .returned (decide (i < stop)) ∧
            view after.locals = locals i ∧ finalCursor = cursor) ∧ steps ≤ test i)
        ⟨view.symm (locals i), heap⟩ cursor)
    (bodyMeasured : ∀ i heap, index ≤ i → i < stop →
      ArenaMeasured program w heapLimit depth body
        (fun after control finalCursor steps =>
          (control = .normal ∧ view after.locals = locals (i + 1) ∧ finalCursor = cursor) ∧
            steps ≤ work i)
        ⟨view.symm (locals i), heap⟩ cursor)
    (inside : index ≤ stop) :
    ArenaMeasured program w heapLimit depth (.while guard body)
      (fun finish control finalCursor steps =>
        (control = .normal ∧ view finish.locals = locals stop ∧ finalCursor = cursor) ∧
          steps ≤ whileSumBound test work index stop)
      ⟨view.symm (locals index), heap⟩ cursor := by
  refine (while_count_sum view stop
    (fun i current _ c => index ≤ i ∧ current = locals i ∧ c = cursor)
    test work ?_ ?_ inside ?_).mono_post ?_
  · rintro i _ currentHeap _ within ⟨lo, rfl, rfl⟩
    refine (guardMeasured i currentHeap lo within).mono_post ?_
    rintro _ _ _ _ ⟨⟨tested, same⟩, paid⟩
    exact ⟨⟨tested, lo, same⟩, paid⟩
  · rintro i _ currentHeap _ active ⟨lo, rfl, rfl⟩
    refine (bodyMeasured i currentHeap lo active).mono_post ?_
    rintro _ _ _ _ ⟨⟨normal, advanced⟩, paid⟩
    exact ⟨⟨normal, Nat.le.step lo, advanced⟩, paid⟩
  · exact ⟨le_rfl, view.apply_symm_apply _, rfl⟩
  · rintro _ _ _ _ ⟨⟨normal, _, stopped⟩, paid⟩
    exact ⟨⟨normal, stopped⟩, paid⟩

/-- Use a normally completed measurement with known locals and unchanged
cursor. The continuation receives the heap and step count of that execution
and its proved inequality. The heap need not equal the entry heap. -/
theorem continue_locals
    {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {view : Env Γ ≃ Locals}
    {finalLocals : Locals} {bound : Nat}
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    (measured : ArenaMeasured program w heapLimit depth stmt
      (fun finish control finalCursor steps =>
        (control = .normal ∧ view finish.locals = finalLocals ∧ finalCursor = cursor) ∧
          steps ≤ bound) entry cursor)
    (next : ∀ finalHeap steps, steps ≤ bound →
      post ⟨view.symm finalLocals, finalHeap⟩ .normal cursor steps) :
    ArenaMeasured program w heapLimit depth stmt post entry cursor := by
  refine measured.mono_post ?_
  rintro ⟨actual, finalHeap⟩ _ _ steps ⟨⟨rfl, same, rfl⟩, paid⟩
  change view actual = finalLocals at same
  rw [← view.symm_apply_apply actual, same]
  exact next finalHeap steps paid

end Ram.LanguageCompiler.ArenaMeasured
