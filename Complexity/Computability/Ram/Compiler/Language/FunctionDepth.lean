/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.DepthTactic

/-!
# Uniform call nesting for fixed-heap functions

`function_depth% program fn` packages a sufficient internal call depth with
its proof. A call adds one level to the supplied callee bound. Sequential
calls reuse that capacity, so their bounds combine by maximum. The runner
accounts for the outer invocation separately.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A single internal nesting bound for all realized returns of a function.
Totality, realizability and instruction costs remain separate obligations. -/
abbrev FunctionDepth {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length) :=
  { bound : Nat // FunctionDepthBound program fn (fun _ _ => True) (fun _ _ => bound) }

/-- Infer a uniform depth using the statement rules. Supply a callee proof
with `using helper.property` or several proofs with `using [h₁, h₂]`.
Each loop guard and body must admit uniform bounds at arbitrary states.
Unresolved calls and preconditions fail. -/
syntax (name := functionDepth) "function_depth% " term:max term:max (" using " term:max)? : term

macro_rules
  | `(function_depth% $program $fn $[using $callee]?) =>
    `(show FunctionDepth $program $fn from
        ⟨_, by
          ram_source_depth_intro
          intro _ _
          apply StmtDepthBound.mono
          · ram_source_depth_step +loops $[using $callee]?
          · exact Nat.le_refl _⟩)

end Ram.LanguageCompiler
