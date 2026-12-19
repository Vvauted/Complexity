/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.CostTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Bound

/-!
# Uniform costs for source fragments

Use `fragment_cost% program stmt` to infer a single step bound before choosing
the word width, heap limit, call depth or entry state. For example, a counted
loop can reuse its guard's bound on every round and on the final test.
Termination and arena readiness remain part of the measurement.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}

/-- A core step bound for every ready execution of this source statement. -/
abbrev FragmentCost (program : Complexity.Language.Program signatures)
    (stmt : Complexity.Language.Stmt signatures Γ result) :=
  { bound : Nat // ∀ w heapLimit depth entry,
    StmtArenaCostBound program w heapLimit depth stmt entry bound }

/-- Infer the bound from the structural arena rules. Every obligation must close. -/
macro "fragment_cost% " program:term:max stmt:term:max : term =>
  `(show FragmentCost $program $stmt from by
      unfold FragmentCost
      ram_source_fragment_cost <;> fail "could not infer a uniform arena cost for this fragment")

/-- Attach the uniform bound to the same measured execution, preserving all observations. -/
theorem FragmentCost.with_bound {program : Complexity.Language.Program signatures}
    {stmt : Complexity.Language.Stmt signatures Γ result}
    (cost : FragmentCost program stmt) {w heapLimit depth cursor : Nat}
    {entry : Complexity.Language.State Γ}
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    (measured : ArenaMeasured program w heapLimit depth stmt post entry cursor) :
    ArenaMeasured program w heapLimit depth stmt
      (fun finish control finalCursor steps =>
        post finish control finalCursor steps ∧ steps ≤ cost.val) entry cursor :=
  measured.with_bound (cost.property w heapLimit depth entry)

end Ram.LanguageCompiler
