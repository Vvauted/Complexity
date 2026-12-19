/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionExecution

/-!
# Combining an operation's observation and cost

When a later call depends on an earlier result, a bound for every possible
return value can be too weak. Carry the actual value, heap and step inequality
together through the measured continuation. The two initialization instructions
are charged by a function certificate and excluded by a statement certificate.
-/

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

universe u

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {w limit depth cursor : Nat} {Γ : List Ty} {result : Ty}
  {stmt : Complexity.Language.Stmt signatures Γ result}

/-- Keep a measured callee's full postcondition and attach the indexed
function bound to that very return. A following operation may use both. -/
theorem with_call_bound {X : Type u} {args : X → Env Γ} {pre : X → Heap → Prop}
    {bound : X → Nat} {heap : Heap} {x : X}
    {P : Complexity.Language.State Γ → Value result → Nat → Nat → Prop}
    (measured : ArenaMeasured program w limit depth stmt
      (fun finish control c s => ∃ value, control = .returned value ∧ P finish value c s)
      ⟨args x, heap⟩ cursor)
    (bounded : FunctionArenaCostBound program stmt args pre w limit depth bound)
    (allowed : pre x heap) :
    ArenaMeasured program w limit depth stmt
      (fun finish control c s =>
        ∃ value, control = .returned value ∧ P finish value c s ∧ s + 2 ≤ bound x)
      ⟨args x, heap⟩ cursor := by
  obtain ⟨finish, value, c, s, execution, ready, cost, observed⟩ :=
    exists_returned_iff.mp measured
  exact exists_returned_iff.mpr ⟨finish, value, c, s, execution, ready, cost, observed,
    bounded x heap allowed finish value execution ready cost⟩

/-- Attach an independent statement bound to the actual observation.
This also handles fragments that finish normally without returning a value. -/
theorem with_bound {entry : Complexity.Language.State Γ}
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop} {bound : Nat}
    (measured : ArenaMeasured program w limit depth stmt post entry cursor)
    (bounded : StmtArenaCostBound program w limit depth stmt entry bound) :
    ArenaMeasured program w limit depth stmt
      (fun finish control finalCursor steps =>
        post finish control finalCursor steps ∧ steps ≤ bound) entry cursor := by
  obtain ⟨finish, control, finalCursor, steps, execution, ready, cost, observed⟩ := measured
  exact ⟨finish, control, finalCursor, steps, execution, ready, cost, observed,
    bounded execution ready cost⟩

/-- Close a measured body using an independent structural cost proof. -/
theorem with_stmt_bound {bound : Nat} {entry : Complexity.Language.State Γ}
    {P : Complexity.Language.State Γ → Value result → Nat → Nat → Prop}
    (measured : ArenaMeasured program w limit depth stmt
      (fun finish control c s => ∃ value, control = .returned value ∧ P finish value c s)
      entry cursor)
    (bounded : StmtArenaCostBound program w limit depth stmt entry bound) :
    ArenaMeasured program w limit depth stmt
      (fun _ control _ s => ∃ value, control = .returned value ∧ s ≤ bound)
      entry cursor := by
  apply (measured.with_bound bounded).mono_post
  rintro _ _ _ _ ⟨⟨value, returned, _⟩, steps⟩
  exact ⟨value, returned, steps⟩

end Ram.LanguageCompiler.ArenaMeasured
