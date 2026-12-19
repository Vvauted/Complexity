/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedCall

/-!
# Continue after an imported in-place operation

A source call used as a statement has a skip continuation inside the
call and a sequence outside it. Restore the caller's locals and keep
the actual callee heap. Sequence overhead is paid on normal completion.
-/

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

/-- Apply a fixed-placement callee to a standalone call, then measure
the caller's continuation with its full original nesting allowance. -/
theorem call_fixed_seq_imported
    {source target : List Signature}
    {sourceProgram : Complexity.Language.Program source}
    {targetProgram : Complexity.Language.Program target} {map : SignatureMap source target}
    (embedded : sourceProgram.Embeds map targetProgram)
    (fn : Fin source.length) {Γ : List Ty} {result : Ty}
    {args : Args Γ source[fn].params}
    {continuation : Complexity.Language.Stmt target Γ result}
    {entry : Complexity.Language.State Γ}
    {w limit depth cursor final tailBound : Nat}
    {feasible pre priced : Env source[fn].params → Heap → Prop}
    {post : Env source[fn].params → Heap → Value source[fn].result → Heap → Prop}
    {bound : Env source[fn].params → Heap → Nat}
    (realizable : FunctionRealizable sourceProgram w depth fn feasible)
    (specification : FunctionTotal sourceProgram fn pre post)
    (bounded : FunctionCostBound sourceProgram fn priced bound)
    (arguments : EnvFits w (args.eval entry.locals))
    (allowed : feasible (args.eval entry.locals) entry.heap)
    (input : pre (args.eval entry.locals) entry.heap)
    (paid : priced (args.eval entry.locals) entry.heap)
    (tail : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      ValueFits w value → ArenaReturns targetProgram w limit (depth + 1) continuation
        ⟨entry.locals, heap⟩ cursor final tailBound) :
    ArenaReturns targetProgram w limit (depth + 1)
      (.seq (Complexity.Language.Stmt.callOfEq (map.toFun fn) (map.signature_eq fn) args .skip)
        continuation)
      entry cursor final
      (callCost targetProgram (map.toFun fn) (bound (args.eval entry.locals) entry.heap) + 2 +
        tailBound) := by
  obtain ⟨finish, value, realized⟩ := realizable (args.eval entry.locals) entry.heap allowed
  have observed := specification.postcondition input realized.erase
  obtain ⟨steps, cost⟩ := realized.exists_cost
  have charge := bounded _ _ paid realized cost
  apply ArenaMeasured.seq
  refine ArenaMeasured.call_exact_imported embedded (fn := fn) rfl (args := args)
    (entry := entry) (continuation := .skip) (callee := realized.erase)
    arguments (cost.arena limit cursor) ?_
  apply ArenaMeasured.skip
  refine (tail value finish.heap observed realized.returned_fits).mono_post ?_
  rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add
    (Nat.add_le_add_right (callCost_mono targetProgram (map.toFun fn) charge) 2) le⟩

end Ram.LanguageCompiler.ArenaReturns
