/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Realization
import Complexity.Language.Effects

/-!
# Arena readiness through local completion

The frontend initializes a pending result to `none` and inspects it after a
normal block execution. The enclosing function can return its payload, or a
nested block can copy it to an outer pending slot. Both wrappers preserve the
block's arena cursors. The rules below retain the actual intermediate state,
including changes to the heap and enclosing locals.
-/

namespace Ram.LanguageCompiler.ArenaReady

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Γ : List Ty} {entry finish : Complexity.Language.State Γ}
variable {w heapLimit depth cursor finalCursor : Nat}

/-- Peel the local block that supplies a function's returned value. The block
cannot return directly, so the final match identifies its pending result with
the actual return. Use this equation in the block's readiness proof. -/
theorem localReturn {result : Ty} {returned : Value result}
    {block : Complexity.Language.Stmt signatures (.option result :: Γ) result}
    (execution : Complexity.Language.Exec program
      (.letPrim (.none result) (.seq block (.matchOption (.var .here) .skip
        (.ret (.var .here))))) entry finish (.returned returned))
    (noReturn : block.NoReturn)
    (fits : ValueFits w returned)
    (ready : ∀ middle (body : Complexity.Language.Exec program block
        (.cons (τ := .option result) none entry) middle .normal),
      middle.locals.head = some returned →
        ArenaReady body w heapLimit depth cursor finalCursor) :
    ArenaReady execution w heapLimit depth cursor finalCursor := by
  cases execution with
  | letPrim sequence =>
      apply ArenaReady.letPrim (body := sequence) trivial
      cases sequence with
      | seqNormal body tail =>
          cases tail with
          | matchNone _ skipped => cases skipped
          | matchSome selected returnedExec =>
              cases returnedExec
              exact .seqNormal (ready _ body selected)
                (.matchSome (selected := selected) fits (.ret _ _ fits))
      | seqReturn body => exact False.elim (body.not_returned noReturn _ rfl)

/-- Commit a nested block's pending result into an enclosing slot. Normal
execution rules out a direct return. A `some` assignment needs a positive
width for the tag and a range proof for the selected payload. The empty
branch skips the assignment and needs no payload fact. -/
theorem commit {result τ : Ty} {pending : Var Γ (.option τ)}
    {block : Complexity.Language.Stmt signatures (.option τ :: Γ) result}
    (execution : Complexity.Language.Exec program
      (.letPrim (.none τ) (.seq block (.matchOption (.var .here) .skip
        (Stmt.LocalReturn.store (.there (.there pending)) (.var .here)))))
      entry finish .normal)
    (hw : 0 < w)
    (fits : ∀ middle (_body : Complexity.Language.Exec program block
        (.cons (τ := .option τ) none entry) middle .normal) (payload : Value τ),
      middle.locals.head = some payload → ValueFits w payload)
    (ready : ∀ middle (body : Complexity.Language.Exec program block
        (.cons (τ := .option τ) none entry) middle .normal),
      ArenaReady body w heapLimit depth cursor finalCursor) :
    ArenaReady execution w heapLimit depth cursor finalCursor := by
  cases execution with
  | letPrim sequence =>
      apply ArenaReady.letPrim (body := sequence) trivial
      cases sequence with
      | seqNormal body tail =>
          apply ArenaReady.seqNormal (tail := tail) (ready _ body)
          cases tail with
          | matchNone selected skipped =>
              cases skipped
              exact .matchNone (selected := selected) (.skip _)
          | matchSome selected stored =>
              have payloadFits := fits _ body _ selected
              cases stored
              exact .matchSome (selected := selected) payloadFits
                (.assign _ _ _ ⟨Nat.one_lt_two_pow (Nat.ne_of_gt hw), payloadFits⟩)

end Ram.LanguageCompiler.ArenaReady
