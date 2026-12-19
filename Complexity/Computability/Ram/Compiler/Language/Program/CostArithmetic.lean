/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.WrapperTactic

/-!
# Arithmetic after composing a wrapper

Use `[program_cost_simps]` for equations exposing the numeric value of
a proved operation budget. The equations do not establish readiness or
introduce a cost assumption. They simplify applications of certificates
already present in the proof. They are independent of the global simp set.
-/

register_simp_attr program_cost_simps

/-- Normalize the arguments of operations selected by a wrapper proof,
unfold registered cost equations, expose the actual fixed call charges,
then check the arithmetic. The entire step fails if a proof is missing. -/
macro "program_cost_arith" : tactic =>
  `(tactic| (
    simp (config := { failIfUnchanged := false }) only
      [Complexity.Language.Args.eval, Complexity.Language.Atom.eval,
       Complexity.Language.Env.head, Complexity.Language.Env.cons_here,
       Complexity.Language.Env.cons_there, program_cost_simps] at * <;>
      program_wrapper_steps <;> omega))
