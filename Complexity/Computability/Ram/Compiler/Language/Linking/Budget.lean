/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.Linking.Depth
import Complexity.Computability.Ram.Compiler.Language.Linking.Verification

/-!
# Link a uniform price and nesting proof together

Use a library budget at the imported slot of a larger program. Linking
requires evidence about the actual bodies, including their internal calls.
The caller retains the target program's code, word and frame obligations.
-/

namespace Ram.LanguageCompiler.FunctionBudget

open Complexity.Language

variable {source target : List Signature}
  {p : Complexity.Language.Program source} {q : Complexity.Language.Program target}
  {map : SignatureMap source target} {fn : Fin source.length}

/-- Uniform preconditions and bounds ignore the environment. -/
private theorem cast_uniform {s t : Signature} {α : Type} (eq : s = t) (v : α) :
    cast (congrArg (fun a => Env a.params → Heap → α) eq) (fun _ _ => v) =
      fun _ _ => v := by
  cases eq
  rfl

/-- Move both certificates to the corresponding function in the linked
table. The caller can pass the result directly to `function_budget%`. -/
def renameCalls (budget : FunctionBudget p fn) (embedded : p.Embeds map q) :
    FunctionBudget q (map.toFun fn) where
  price := ⟨budget.price.val, by
    have proof := FunctionCostBound.renameCalls embedded budget.price.property
    rw [cast_uniform (map.signature_eq fn).symm True,
      cast_uniform (map.signature_eq fn).symm budget.price.val] at proof
    exact proof⟩
  nesting := ⟨budget.nesting.val, by
    have proof := FunctionDepthBound.renameCalls embedded budget.nesting.property
    rw [cast_uniform (map.signature_eq fn).symm True,
      cast_uniform (map.signature_eq fn).symm budget.nesting.val] at proof
    exact proof⟩

/-- The outer call also retains its price. Frame and code capacity for a
launch in the larger table must still be checked there. -/
theorem steps_renameCalls (budget : FunctionBudget p fn) (embedded : p.Embeds map q) :
    (budget.renameCalls embedded).steps = budget.steps := by
  have lengths : (fun e : Ram.Expr => (e.compile (ABI.scratch (programControl q))).length) =
      (fun e : Ram.Expr => (e.compile (ABI.scratch (programControl p))).length) :=
    funext fun e => e.compile_length_eq _ _
  simp only [steps, renameCalls, LocalCompiler.Function.callSteps_eq, lengths,
    lowerFunc_params_embeds embedded fn, lowerFunc_results_embeds embedded fn,
    lowerFunc_locals_embeds embedded fn]

end Ram.LanguageCompiler.FunctionBudget
