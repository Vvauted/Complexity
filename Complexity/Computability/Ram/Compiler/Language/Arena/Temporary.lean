/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Realization

/-!
# Dropping a temporary allocation

A successful scope around `alloc length initial skip` releases the fresh object
without any intervening write. Its execution supplies the non-escape check.
The generated local return slot stays empty, so the continuation sees the
original locals, heap and cursor. General scope bodies can change old objects.
-/

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {Γ : List Ty} {result : Ty} {kind : CellTy} {entry finish : Complexity.Language.State Γ}
    {control : Control result}

/-- Dropping a fresh allocation immediately leaves no changes to the retained
heap or locals. The scope must have succeeded, even when its length is zero. -/
theorem Complexity.Language.Exec.scope_alloc_skip_eq
    {length : Atom Γ .nat} {initial : Atom Γ kind.toTy}
    (execution : Exec program (.scope (.alloc (kind := kind) length initial .skip))
      entry finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish) :
    finish = entry ∧ control = .normal := by
  cases execution with
  | scope body safe =>
      cases body with
      | alloc skipped =>
          cases skipped
          exact ⟨State.ext rfl (Heap.take_alloc_self ..), rfl⟩
  | scopeEscape body escapes =>
      exact False.elim (Control.not_satisfies_scopeFailure _ _ _ _ successful)

namespace Ram.LanguageCompiler.ArenaReady

variable {w heapLimit depth cursor : Nat}

/-- The transient extent must fit at the current cursor. On successful exit
the cursor is restored, independently of the size of the fresh object. -/
theorem temporary_of_exec {length : Atom Γ .nat} {initial : Atom Γ kind.toTy}
    (execution : Complexity.Language.Exec program
      (.scope (.alloc (kind := kind) length initial .skip)) entry finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (initialFits : ValueFits w (initial.eval entry.locals))
    (capacity : cursor + length.eval entry.locals ≤ heapLimit) :
    ArenaReady execution w heapLimit depth cursor cursor := by
  apply scope_of_exec execution successful
  intro after outcome body success
  cases body with
  | alloc skipped =>
      cases skipped
      exact ⟨_, .alloc initialFits capacity (.skip _)⟩

variable {τ : Ty} {length : Atom (.option τ :: Γ) .nat}
    {initial : Atom (.option τ :: Γ) kind.toTy}
    {commit : Complexity.Language.Stmt signatures (τ :: .option τ :: Γ) result}

/-- The allocation cannot fill the fresh pending slot. Even an arbitrary
`some` branch is unreachable, including a store into an enclosing slot. -/
theorem temporary_commit_of_exec
    (execution : Complexity.Language.Exec program
      (.letPrim (.none τ) (.seq (.scope (.alloc (kind := kind) length initial .skip))
        (.matchOption (.var .here) .skip commit))) entry finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (initialFits : ValueFits w (initial.eval (.cons none entry.locals)))
    (capacity : cursor + length.eval (.cons none entry.locals) ≤ heapLimit) :
    finish = entry ∧ control = .normal ∧ ArenaReady execution w heapLimit depth cursor cursor := by
  cases execution with
  | letPrim body =>
      have actualBody := body
      cases body with
      | seqNormal scopedExecution branch =>
          obtain ⟨rfl, _⟩ := scopedExecution.scope_alloc_skip_eq trivial
          have actualBranch := branch
          cases branch with
          | matchNone selected skipped =>
              cases skipped
              exact ⟨rfl, rfl, .letPrim (body := actualBody) trivial
                (.seqNormal (head := scopedExecution) (tail := actualBranch)
                  (temporary_of_exec scopedExecution trivial initialFits capacity)
                  (.matchNone (selected := selected) (.skip _)))⟩
          | matchSome selected stored => cases selected
      | seqReturn scopedExecution =>
          cases (scopedExecution.scope_alloc_skip_eq trivial).2
      | seqFault failed => exact False.elim successful

/-- Pass the actual successful suffix of a generated temporary block to the
caller at the original state and cursor. The suffix can retain allocations. -/
theorem temporary_seq_of_exec {finalCursor : Nat}
    {tail : Complexity.Language.Stmt signatures Γ result}
    (execution : Complexity.Language.Exec program
      (.seq (.letPrim (.none τ) (.seq (.scope (.alloc (kind := kind) length initial .skip))
        (.matchOption (.var .here) .skip commit))) tail) entry finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (initialFits : ValueFits w (initial.eval (.cons none entry.locals)))
    (capacity : cursor + length.eval (.cons none entry.locals) ≤ heapLimit)
    (tailReady : ∀ rest : Complexity.Language.Exec program tail entry finish control,
      control.Satisfies (fun _ => True) (fun _ _ => True) finish →
        ArenaReady rest w heapLimit depth cursor finalCursor) :
    ArenaReady execution w heapLimit depth cursor finalCursor := by
  cases execution with
  | seqNormal head rest =>
      obtain ⟨rfl, _, ready⟩ := temporary_commit_of_exec (depth := depth)
        head trivial initialFits capacity
      exact .seqNormal ready (tailReady rest successful)
  | seqReturn head =>
      cases (temporary_commit_of_exec (depth := depth) head trivial initialFits capacity).2.1
  | seqFault failed => exact False.elim successful

end Ram.LanguageCompiler.ArenaReady
