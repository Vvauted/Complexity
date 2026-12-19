/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.CostBound
import Complexity.Computability.Ram.Compiler.Language.Validity

/-!
# Uniform arena prices for compiled functions

The same core bound can be used inside another call or at a halted invocation.
It applies to ready executions and supplies neither readiness nor termination.
With `Arena.CostTactic` imported, `ram_source_arena_cost` can infer the
core bound directly at an `ArenaPrice` goal.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature}

/-- A core instruction bound uniform in word width, heap limit and initial state. -/
abbrev ArenaPrice (program : Complexity.Language.Program signatures)
    (fn : Fin signatures.length) (depth : Nat) :=
  { bound : Nat // ∀ w heapLimit initial,
    StmtArenaCostBound program w heapLimit depth (program.body fn) initial bound }

namespace ArenaPrice

variable {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {depth w heapLimit : Nat}

/-- Specialize the core bound at the actual entry state of a measured body. -/
theorem core (price : ArenaPrice program fn depth)
    (initial : Complexity.Language.State signatures[fn].params) :
    StmtArenaCostBound program w heapLimit depth (program.body fn) initial price.val :=
  price.property w heapLimit initial

/-- Include initialization for a nested call. The caller accounts for the call itself. -/
theorem callee (price : ArenaPrice program fn depth) :
    FunctionArenaCostBound program (program.body fn) id (fun _ _ => True)
      w heapLimit depth (fun _ => price.val + 2) :=
  FunctionArenaCostBound.of_stmt (coreBound := fun _ => price.val)
    (fun _ _ _ => price.core _)

/-- Include initialization, the outer call and the terminal halt exactly once. -/
def invocation (price : ArenaPrice program fn depth) : Nat :=
  LocalCompiler.Function.callSteps (programControl program) (lowerFunc program fn)
    (price.val + 2) + 1

end ArenaPrice

end Ram.LanguageCompiler
