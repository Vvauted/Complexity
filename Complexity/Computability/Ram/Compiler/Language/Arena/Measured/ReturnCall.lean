/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Call
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return

/-!
# Calls in a measured return

The callee's source contract describes the same return that supplies the
instruction bound, result range and next arena cursor. Sequential calls
share the caller's available nesting and add their instruction counts.
-/

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

/-- Bind a measured callee's return at its actual arguments and heap.
The continuation resumes with the caller's locals, the callee's final heap
and its exact cursor. The call charge includes body initialization once. -/
theorem call {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {Γ : List Ty} {result : Ty}
    {args : Args Γ signatures[fn].params}
    {continuation : Complexity.Language.Stmt signatures (signatures[fn].result :: Γ) result}
    {entry : Complexity.Language.State Γ}
    {w limit depth cursor next final calleeBound tailBound : Nat}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (callee : ArenaReturns program w limit depth (program.body fn)
      ⟨args.eval entry.locals, entry.heap⟩ cursor next calleeBound)
    (specification : FunctionTotal program fn pre post)
    (input : pre (args.eval entry.locals) entry.heap)
    (arguments : EnvFits w (args.eval entry.locals))
    (tail : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      ValueFits w value → ArenaReturns program w limit (depth + 1) continuation
        (Complexity.Language.State.cons value ⟨entry.locals, heap⟩) next final tailBound) :
    ArenaReturns program w limit (depth + 1) (.call fn args continuation)
      entry cursor final (callCost program fn (calleeBound + 2) + tailBound) := by
  refine ArenaMeasured.call_measured (fn := fn) rfl (args := args)
    (continuation := continuation) (entry := entry) arguments
    (ArenaMeasured.with_spec (P := fun _ _ c s => c = next ∧ s ≤ calleeBound)
      callee specification input) ?_
  rintro finish value _ _ ⟨⟨rfl, paid⟩, observed⟩ fits
  refine (tail value finish.heap observed fits).mono_post ?_
  rintro _ _ _ _ ⟨v, rfl, rfl, bounded⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add
    (callCost_mono program fn (Nat.add_le_add_right paid 2)) bounded⟩

end Ram.LanguageCompiler.ArenaReturns
