/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Call
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturningPost

/-!
# Calling a measured body with a value and heap postcondition

`ArenaMeasured.call_of_body` applies a measured return at the actual arguments
and heap. The continuation starts at the callee's final cursor and uses the
actual core count, with the callee's budget available as an upper bound.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Separate variable work from the remaining call charge. With `extra = 2`
the remaining charge includes the function's return flag initialization. -/
theorem callCost_add {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length)
    (k extra : Nat) : callCost program fn (k + extra) = k + callCost program fn extra := by
  rw [callCost_eq_add program fn (k + extra), callCost_eq_add program fn extra, Nat.add_assoc]

namespace ArenaMeasured

/-- Bind a measured return in the caller's locals. The continuation receives
the result, final heap and core count of the same execution. The call charge
includes the two initialization steps and the compiler's calling convention. -/
theorem call_of_body {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {w limit depth cursor after : Nat} {Γ : List Ty} {result : Ty}
    {args : Args Γ signatures[fn].params}
    {continuation : Complexity.Language.Stmt signatures (signatures[fn].result :: Γ) result}
    {entry : Complexity.Language.State Γ}
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    {spec : Value signatures[fn].result → Heap → Prop} {budget : Nat}
    (fits : EnvFits w (args.eval entry.locals))
    (callee : ArenaReturnsWith program w limit depth (program.body fn)
      ⟨args.eval entry.locals, entry.heap⟩ cursor after budget spec)
    (next : ∀ v f k, k ≤ budget → spec v f →
      ArenaMeasured program w limit (depth + 1) continuation
        (fun s ctrl last steps => post s.tail ctrl last (callCost program fn (k + 2) + steps))
        (Complexity.Language.State.cons v ⟨entry.locals, f⟩) after) :
    ArenaMeasured program w limit (depth + 1) (.call fn args continuation) post entry cursor := by
  refine call_measured (fn := fn) rfl (args := args) (continuation := continuation)
    (entry := entry) (P := fun s v last k => last = after ∧ k ≤ budget ∧ spec v s.heap)
    fits callee ?_
  rintro s v _ k ⟨rfl, paid, result⟩ _
  exact next v s.heap k paid result

end ArenaMeasured
end Ram.LanguageCompiler
