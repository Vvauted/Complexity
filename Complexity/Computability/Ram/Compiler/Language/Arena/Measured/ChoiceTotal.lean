/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured
import Complexity.Language.Verification

/-!
# Reusing source totality at measured decisions

The selection equation specializes the original source postconditions to the
executed branch. Measurement still requires the branch's resource proof,
including the range of an option payload copied into a local.
-/

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w heapLimit depth : Nat} {Γ : List Ty} {result : Ty}
variable {normal : Complexity.Language.State Γ → Prop}
variable {returned : Value result → Complexity.Language.State Γ → Prop}
variable {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
variable {entry : Complexity.Language.State Γ} {cursor : Nat}

section
variable {condition : Atom Γ .bool} {yes no : Complexity.Language.Stmt signatures Γ result}

/-- A known true guard requires a measurement only for the true branch. -/
theorem iteTrue_of_total
    (total : TotalWP program (.ite condition yes no) normal returned entry)
    (selected : condition.eval entry.locals = true)
    (body : TotalWP program yes normal returned entry →
      ArenaMeasured program w heapLimit depth yes
        (fun finish control finalCursor steps => post finish control finalCursor (steps + 3))
        entry cursor) :
    ArenaMeasured program w heapLimit depth (.ite condition yes no) post entry cursor := by
  rw [TotalWP.ite_iff, if_pos selected] at total
  exact iteTrue selected (body total)

/-- A known false guard requires a measurement only for the false branch. -/
theorem iteFalse_of_total
    (total : TotalWP program (.ite condition yes no) normal returned entry)
    (selected : condition.eval entry.locals = false)
    (body : TotalWP program no normal returned entry →
      ArenaMeasured program w heapLimit depth no
        (fun finish control finalCursor steps => post finish control finalCursor (steps + 2))
        entry cursor) :
    ArenaMeasured program w heapLimit depth (.ite condition yes no) post entry cursor := by
  rw [TotalWP.ite_iff, selected, if_neg Bool.false_ne_true] at total
  exact iteFalse selected (body total)

/-- For a symbolic guard, each branch receives its selection equation and source proof. -/
theorem ite_of_total
    (total : TotalWP program (.ite condition yes no) normal returned entry)
    (yesBranch : condition.eval entry.locals = true → TotalWP program yes normal returned entry →
      ArenaMeasured program w heapLimit depth yes
        (fun finish control finalCursor steps => post finish control finalCursor (steps + 3))
        entry cursor)
    (noBranch : condition.eval entry.locals = false → TotalWP program no normal returned entry →
      ArenaMeasured program w heapLimit depth no
        (fun finish control finalCursor steps => post finish control finalCursor (steps + 2))
        entry cursor) :
    ArenaMeasured program w heapLimit depth (.ite condition yes no) post entry cursor := by
  cases selected : condition.eval entry.locals with
  | true => exact iteTrue_of_total total selected (yesBranch selected)
  | false => exact iteFalse_of_total total selected (noBranch selected)

end

/-- Specialize totality at the actual tag. The payload binder is removed from
both source postconditions and the measured observation on exit. -/
theorem matchOption_of_total {τ : Ty} {value : Atom Γ (.option τ)}
    {noneBranch : Complexity.Language.Stmt signatures Γ result}
    {someBranch : Complexity.Language.Stmt signatures (τ :: Γ) result}
    (total : TotalWP program (.matchOption value noneBranch someBranch) normal returned entry)
    (absent : value.eval entry.locals = none →
      TotalWP program noneBranch normal returned entry →
      ArenaMeasured program w heapLimit depth noneBranch
        (fun finish control finalCursor steps => post finish control finalCursor (steps + 2))
        entry cursor)
    (present : ∀ payload, value.eval entry.locals = some payload →
      TotalWP program someBranch (fun finish => normal finish.tail)
        (fun v finish => returned v finish.tail) (Complexity.Language.State.cons payload entry) →
      ValueFits w (τ := τ) payload ∧
        ArenaMeasured program w heapLimit depth someBranch
          (fun finish control finalCursor steps =>
            post finish.tail control finalCursor (2 * fieldCount τ + steps + 3))
          (Complexity.Language.State.cons payload entry) cursor) :
    ArenaMeasured program w heapLimit depth (.matchOption value noneBranch someBranch)
      post entry cursor := by
  rw [TotalWP.matchOption_iff] at total
  apply matchOption
  · intro selected
    rw [selected] at total
    exact absent selected total
  · intro payload selected
    rw [selected] at total
    exact present payload selected total

end Ram.LanguageCompiler.ArenaMeasured
