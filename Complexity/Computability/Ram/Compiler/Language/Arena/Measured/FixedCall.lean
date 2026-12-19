/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Realization.Function

/-!
# Measured calls to fixed-placement functions

A realized execution supplies the source return, its word range and the
execution priced by the function bound. Fixed placement preserves the arena
cursor even when the function writes through its arguments.
-/

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

/-- Call an embedded function at its original signature. The continuation sees
the actual final heap. The source function bound includes initialization,
and the target table determines the enclosing call overhead. -/
theorem call_fixed_imported
    {source target : List Signature}
    {sourceProgram : Complexity.Language.Program source}
    {targetProgram : Complexity.Language.Program target} {map : SignatureMap source target}
    (embedded : sourceProgram.Embeds map targetProgram)
    (fn : Fin source.length) {Γ : List Ty} {result : Ty}
    {args : Args Γ source[fn].params}
    {continuation : Complexity.Language.Stmt target (source[fn].result :: Γ) result}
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
        (Complexity.Language.State.cons value ⟨entry.locals, heap⟩) cursor final tailBound) :
    ArenaReturns targetProgram w limit (depth + 1)
      (Complexity.Language.Stmt.callOfEq (map.toFun fn) (map.signature_eq fn) args continuation)
      entry cursor final
      (callCost targetProgram (map.toFun fn) (bound (args.eval entry.locals) entry.heap) +
        tailBound) := by
  obtain ⟨finish, value, realized⟩ := realizable (args.eval entry.locals) entry.heap allowed
  have observed := specification.postcondition input realized.erase
  obtain ⟨steps, cost⟩ := realized.exists_cost
  have charge := bounded _ _ paid realized cost
  refine ArenaMeasured.call_exact_imported embedded (fn := fn) rfl (args := args)
    (entry := entry) (continuation := continuation) (callee := realized.erase)
    arguments (cost.arena limit cursor) ?_
  refine (tail value finish.heap observed realized.returned_fits).mono_post ?_
  rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add (callCost_mono targetProgram (map.toFun fn) charge) le⟩

/-- A local fixed-placement call uses the identity embedding of the caller. -/
theorem call_fixed {signatures : List Signature} {program : Complexity.Language.Program signatures}
    (fn : Fin signatures.length) {Γ : List Ty} {result : Ty}
    {args : Args Γ signatures[fn].params}
    {continuation : Complexity.Language.Stmt signatures (signatures[fn].result :: Γ) result}
    {entry : Complexity.Language.State Γ}
    {w limit depth cursor final tailBound : Nat}
    {feasible pre priced : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {bound : Env signatures[fn].params → Heap → Nat}
    (realizable : FunctionRealizable program w depth fn feasible)
    (specification : FunctionTotal program fn pre post)
    (bounded : FunctionCostBound program fn priced bound)
    (arguments : EnvFits w (args.eval entry.locals))
    (allowed : feasible (args.eval entry.locals) entry.heap)
    (input : pre (args.eval entry.locals) entry.heap)
    (paid : priced (args.eval entry.locals) entry.heap)
    (tail : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      ValueFits w value → ArenaReturns program w limit (depth + 1) continuation
        (Complexity.Language.State.cons value ⟨entry.locals, heap⟩) cursor final tailBound) :
    ArenaReturns program w limit (depth + 1) (.call fn args continuation) entry cursor final
      (callCost program fn (bound (args.eval entry.locals) entry.heap) + tailBound) :=
  call_fixed_imported (Complexity.Language.Program.Embeds.refl program) fn
    (args := args) (entry := entry) (continuation := continuation)
    realizable specification bounded arguments allowed input paid tail

end Ram.LanguageCompiler.ArenaReturns
