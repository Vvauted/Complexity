/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedCall

/-!
# Calling a fixed-placement function from a measured block

Use `ArenaReturns.call_fixed` for a local function or
`ArenaReturns.call_fixed_imported` with a proof that the target contains
the relocated body. Both take three independent contracts for the function.
Realizability supplies a successful execution at the chosen width and depth.
Totality gives its source postcondition. The cost bound prices that execution
including initialization. Supply each contract's own input premise.

The example forwards the result. The continuation needs only the range proof
for the newly bound local. A caller that reads a modified buffer can instead
use the postcondition at the returned heap. An unchanged cursor permits
writes and gives no frame guarantee for aliases. For an allocating callee
use a measured call with its actual final cursor.
-/

namespace ComplexityDocs.Verification.FixedCall

open Complexity.Language Ram.LanguageCompiler

#check ArenaReturns.call_fixed
#check ArenaReturns.call_fixed_imported

example {source target : List Signature} {sourceProgram : Program source}
    {targetProgram : Program target} {map : SignatureMap source target}
    (embedded : sourceProgram.Embeds map targetProgram)
    (fn : Fin source.length) {Γ : List Ty}
    {args : Args Γ source[fn].params}
    {entry : Complexity.Language.State Γ}
    {w limit depth cursor : Nat}
    {feasible pre priced : Env source[fn].params → Heap → Prop}
    {post : Env source[fn].params → Heap → Value source[fn].result → Heap → Prop}
    {bound : Env source[fn].params → Heap → Nat}
    (realizable : FunctionRealizable sourceProgram w depth fn feasible)
    (specification : FunctionTotal sourceProgram fn pre post)
    (bounded : FunctionCostBound sourceProgram fn priced bound)
    (arguments : EnvFits w (args.eval entry.locals))
    (allowed : feasible (args.eval entry.locals) entry.heap)
    (input : pre (args.eval entry.locals) entry.heap)
    (paid : priced (args.eval entry.locals) entry.heap) :
    ArenaReturns targetProgram w limit (depth + 1)
      (Stmt.callOfEq (map.toFun fn) (map.signature_eq fn) args (.ret (.var .here)))
      entry cursor cursor
      (callCost targetProgram (map.toFun fn) (bound (args.eval entry.locals) entry.heap) +
        (2 * fieldCount source[fn].result + 2)) := by
  refine ArenaReturns.call_fixed_imported embedded fn (args := args) (entry := entry)
    (continuation := .ret (.var .here)) realizable specification bounded ?_ allowed input ?_ ?_
  · fail_if_success solve | clear arguments; assumption
    exact arguments
  · fail_if_success solve | clear paid; assumption
    exact paid
  · intro value heap observed fits
    exact ArenaMeasured.ret (value := .var .here) fits ⟨_, rfl, rfl, Nat.le_refl _⟩

end ComplexityDocs.Verification.FixedCall
