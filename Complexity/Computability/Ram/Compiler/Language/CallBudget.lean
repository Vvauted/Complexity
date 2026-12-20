/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.FunctionBudgetOn
import Complexity.Computability.Ram.Compiler.Language.CallInputs

/-!
# Infer a domain-specific budget from a chain of calls

`function_budget% program fn on pre using [(resource, spec), ...]`
fixes a work and a nesting bound before opening the input. Supply one pair
per call in execution order. Use `via embedding` when every pair belongs
to one imported table. The last straight-line statement contributes its own
price. Sequential calls share capacity.

The chosen bounds may refer to mathematical parameters in the surrounding
context. A missing postcondition, an unpriced continuation or a price that
still depends on a fresh returned value prevents elaboration. To prove a
bound requiring additional mathematics, use `ram_source_bounds_intro` and
`ram_source_calls` interactively.
-/

namespace Ram.LanguageCompiler

open Lean Elab Tactic

/-- Exact domains can identify the whole argument environment. Try that
before opening the usual curried arguments for a general predicate. -/
elab "ram_source_calls_intro" : tactic => do
  if ← tryTactic (withoutRecover <| focus do
      evalTactic (← `(tactic| apply FunctionWorkDepth.of_stmt))
      liftMetaTactic fun g => return [← Complexity.Language.SourceContract.enter g true]) then
    return
  evalTactic (← `(tactic|
    (ram_source_bounds_intro
     intro _ input
     try change _ ∧ _ at input)))

/-- Derive both prices on a specified domain. The plain `function_budget%`
form remains available for uniform certificates over all inputs. -/
syntax "function_budget% " term:max term:max &"on" term:max
  " using " "[" term,+ "]" (" via " term:max)? : term

macro_rules
  | `(function_budget% $program $fn on $pre using [$pairs,*] $[via $embedding]?) =>
    `(show FunctionBudgetOn $program $fn $pre from
      ⟨_, _, by
        ram_source_calls_intro
        ram_source_calls using [$pairs,*] $[via $embedding]?
        case budget => exact Nat.le_refl _
        case capacity => exact Nat.le_refl _⟩)

end Ram.LanguageCompiler
