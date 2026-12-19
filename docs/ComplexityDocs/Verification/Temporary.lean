/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Temporary
import Complexity.Language.Syntax

/-!
# Reusing temporary storage

[Space bounds](ComplexityDocs/Verification/Space.html) ·
[Verification](ComplexityDocs/Verification.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Temporary`.
When a scratch block only allocates and drops a buffer, use
`ArenaReady.temporary_seq_of_exec` on the sequence with the generated local
return slot. Supply the successful source execution, a range proof for the
initializer and space for the temporary buffer.

## Two independent lengths

The first buffer goes out of scope before the second allocation. Starting
at `cursor`, a limit of `cursor + max n m` suffices, even if one length is zero.
The second buffer still occupies `m` words at the end of the outer body.
-/

namespace ComplexityDocs.Verification.Temporary

open Complexity.Language Ram.LanguageCompiler

source_program Scratch where
  def reuse (n : Nat) (m : Nat) (seed : Nat) : Unit := do
    let result : Unit ← do
      with_scratch do
        with_scratch do
          let trash ← Buffer.alloc n seed
        let retained ← Buffer.alloc m seed
      return
    return result

open Scratch

/-- Both buffers are dropped. Source totality and the final state hold for
all lengths and initializers, before choosing a word width or capacity. -/
theorem outer_total (n m seed : Nat) (heap : Heap) :
    let entry : State _ := ⟨reuse_scope1.View.symm (reuse_scope1.entry (n, m, seed, ())), heap⟩
    TotalWP program reuse_scope1.Code (fun finish => finish = entry) (fun _ _ => False) entry := by
  simp [reuse_scope1.Code, reuse_scope1.Body, reuse_scope2.Code, reuse_scope2.Body,
    Stmt.LocalReturn.resume, ScopeSafe, reuse_scope1.entry, reuse_scope1.view_symm_apply]

variable {w limit depth cursor : Nat}

/-- The continuation starts with the original locals, heap and cursor.
Its own pending slot is still empty, so the allocation of length `m` runs. -/
theorem body_ready (n m seed : Nat) (heap : Heap)
    {finish : State _} {control : Control .unit}
    (execution : Exec program reuse_scope1.Body
      ⟨reuse_scope1.View.symm (reuse_scope1.entry (n, m, seed, ())), heap⟩ finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (fits : seed < 2 ^ w) (capacity : cursor + max n m ≤ limit) :
    ArenaReady execution w limit depth cursor (cursor + m) := by
  have first : cursor + n ≤ limit := by omega
  have second : cursor + m ≤ limit := by omega
  refine ArenaReady.temporary_seq_of_exec execution successful fits first ?_
  intro rest _
  cases rest with
  | matchNone selected allocating =>
      apply ArenaReady.matchNone (selected := selected) (body := allocating)
      cases allocating with
      | alloc skipped =>
          cases skipped
          exact .alloc fits second (.skip _)
  | matchSome selected stopped => cases selected

/-- The outer scope releases the second buffer on that same execution. -/
example (n m seed : Nat) (heap : Heap) (w depth cursor : Nat) (fits : seed < 2 ^ w) :
    let entry : State _ := ⟨reuse_scope1.View.symm (reuse_scope1.entry (n, m, seed, ())), heap⟩
    ∃ execution : Exec program reuse_scope1.Code entry entry .normal,
      ArenaReady execution w (cursor + max n m) depth cursor cursor := by
  obtain ⟨finish, control, execution, post⟩ := outer_total n m seed heap
  cases control with
  | normal =>
      change finish = _ at post
      subst finish
      refine ⟨execution, ArenaReady.scope_of_exec execution trivial ?_⟩
      intro after outcome body success
      exact ⟨_, body_ready n m seed heap body success fits (Nat.le_refl _)⟩
  | returned _ | fault _ => exact False.elim post

/-!
## Why the transient capacity is necessary

For a bare scope, `execution.scope_alloc_skip_eq` gives the unchanged
state and normal control without a resource premise. Use
`ArenaReady.temporary_of_exec` for the cursor. The same successful execution
admits readiness at the exact limit. A smaller limit rules out readiness
for every proposed final cursor.
-/

example (n : Nat) (heap : Heap) (short : limit < cursor + n) (w depth : Nat) :
    ∃ finish control, ∃ execution : Exec program
        (.scope (.alloc (kind := .nat) (.nat n) (.nat 0) .skip))
        ⟨Env.empty, heap⟩ finish (control : Control .unit),
      finish = ⟨Env.empty, heap⟩ ∧ control = .normal ∧
      ArenaReady execution w (cursor + n) depth cursor cursor ∧
      ∀ finalCursor, ¬ ArenaReady execution w limit depth cursor finalCursor := by
  have total : TotalWP program
      (.scope (.alloc (kind := .nat) (.nat n) (.nat 0) .skip) : Stmt _ [] .unit)
      (fun _ => True) (fun _ _ => True) ⟨Env.empty, heap⟩ := by
    simp only [TotalWP.scope_iff, TotalWP.alloc_iff, TotalWP.skip_iff]
    exact ⟨⟨Env.Rooted.empty heap, trivial⟩, trivial⟩
  obtain ⟨finish, control, execution, success⟩ := total
  obtain ⟨same, normal⟩ := execution.scope_alloc_skip_eq success
  refine ⟨finish, control, execution, same, normal,
    ArenaReady.temporary_of_exec execution success (Nat.two_pow_pos w) (Nat.le_refl _), ?_⟩
  intro finalCursor ready
  cases ready with
  | scope allocated =>
      cases allocated with
      | alloc _ capacity _ => exact Nat.not_le_of_gt short capacity

/-!
Even a zero-length allocation checks its initializer. The value `8` does
not fit in three bits. General scratch blocks can also write to older objects.
For those, use `ArenaReady.scope_of_exec` and keep the actual final heap.
-/

example {entry finish : State []} {control : Control .unit}
    (execution : Exec program (.scope (.alloc (kind := .nat) (.nat 0) (.nat 8) .skip))
      entry finish control) :
    ¬ ArenaReady execution 3 cursor depth cursor cursor := by
  intro ready
  cases ready with
  | scope allocated =>
      cases allocated with
      | alloc fits _ _ => exact (by decide : ¬ (8 < 2 ^ 3)) fits

end ComplexityDocs.Verification.Temporary
