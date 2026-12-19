/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured
import Complexity.Language.Verification

/-!
# Measuring a scratch scope from source totality

The source proof checks non-escape on the actual exit. The body measurement
still needs capacity for its temporary allocations before release.
-/

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

/-- Pass source totality into the body and reuse its safety check on the
measured execution. Both exits keep updates to older objects, restore the
entry cursor and pay the six instructions of the compiled scope. -/
theorem scope_of_total {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {w heapLimit depth : Nat}
    {Γ : List Ty} {result : Ty} {body : Complexity.Language.Stmt signatures Γ result}
    {normal : Complexity.Language.State Γ → Prop}
    {returned : Value result → Complexity.Language.State Γ → Prop}
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    {entry : Complexity.Language.State Γ} {cursor : Nat}
    (total : TotalWP program (.scope body) normal returned entry)
    (measure : TotalWP program body
      (fun finish => ScopeSafe entry.heap finish (.normal : Control result) ∧
        normal ⟨finish.locals, finish.heap.take entry.heap.objects.size⟩)
      (fun value finish => ScopeSafe entry.heap finish (.returned value) ∧
        returned value ⟨finish.locals, finish.heap.take entry.heap.objects.size⟩) entry →
      ArenaMeasured program w heapLimit depth body
        (fun finish control _ steps =>
          post ⟨finish.locals, finish.heap.take entry.heap.objects.size⟩ control cursor (steps + 6))
        entry cursor) :
    ArenaMeasured program w heapLimit depth (.scope body) post entry cursor := by
  have child := (TotalWP.scope_iff body).mp total
  have measured := of_totalWP_post (post := fun finish control _ steps =>
      ScopeSafe entry.heap finish control ∧
        post ⟨finish.locals, finish.heap.take entry.heap.objects.size⟩ control cursor (steps + 6))
    child ((measure child).mono_post (by
      intro finish control _ _ outcome property
      refine ⟨?_, outcome⟩
      cases control with
      | normal | returned => exact property.1
      | fault => exact False.elim property))
  obtain ⟨finish, control, _, _, execution, ready, cost, safe, outcome⟩ := measured
  exact ⟨_, control, cursor, _, .scope execution safe, .scope (safe := safe) ready,
    .scope (safe := safe) cost, outcome⟩

end Ram.LanguageCompiler.ArenaMeasured
