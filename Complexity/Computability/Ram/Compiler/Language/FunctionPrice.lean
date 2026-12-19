/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Tactic

/-!
# Uniform costs for fixed-heap functions

`function_cost% program fn` packages the bound inferred by `ram_source_cost`
with its proof. Use `function_cost% program caller using helperCost.property`
to reuse a callee bound. The price includes the function's own initialization
and all internal calls. The outer invocation and halt are charged separately.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A single upper bound for every realized return, independent of the arguments,
heap, word width and call depth. Realizability and totality remain separate. -/
abbrev FunctionPrice {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length) :=
  { bound : Nat // FunctionCostBound program fn (fun _ _ => True) (fun _ _ => bound) }

/-- Choose a single witness before introducing arguments. Reflexivity fixes it
to the derived charge. Unresolved calls, preconditions and loops fail. -/
syntax (name := functionCost) "function_cost% " term:max term:max (" using " term:max)? : term

macro_rules
  | `(function_cost% $program $fn $[using $callee]?) =>
    `(show FunctionPrice $program $fn from
        ⟨_, by
          ram_source_cost $[using $callee]? <;>
            first | exact Nat.le_refl _ | fail "could not infer a uniform function cost"⟩)

end Ram.LanguageCompiler
