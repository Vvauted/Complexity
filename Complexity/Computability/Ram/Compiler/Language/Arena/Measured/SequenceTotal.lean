/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured
import Complexity.Language.Verification

/-!
# Resume a measured sequence from source totality

A separately measured prefix may retain facts about its heap, cursor and cost
that the source specification omits. Combine both proofs at its actual exit.
-/

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

/-- Keep the measured prefix postcondition on both paths. On normal completion
source determinism supplies totality of the suffix at the measured state.
An early return supplies the source result directly and pays only the prefix
and the sequence's return overhead. -/
theorem seq_measured_of_total {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {w heapLimit depth : Nat}
    {Γ : List Ty} {result : Ty} {first second : Complexity.Language.Stmt signatures Γ result}
    {normal : Complexity.Language.State Γ → Prop}
    {returned : Value result → Complexity.Language.State Γ → Prop}
    {P post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    {entry : Complexity.Language.State Γ} {cursor : Nat}
    (total : TotalWP program (.seq first second) normal returned entry)
    (head : ArenaMeasured program w heapLimit depth first P entry cursor)
    (next : ∀ middle middleCursor firstSteps,
      P middle .normal middleCursor firstSteps →
      TotalWP program second normal returned middle →
      ArenaMeasured program w heapLimit depth second
        (fun finish control finalCursor secondSteps =>
          post finish control finalCursor (firstSteps + 2 + secondSteps)) middle middleCursor)
    (early : ∀ middle value middleCursor firstSteps,
      P middle (.returned value) middleCursor firstSteps → returned value middle →
      post middle (.returned value) middleCursor (firstSteps + 3)) :
    ArenaMeasured program w heapLimit depth (.seq first second) post entry cursor := by
  apply seq
  apply of_totalWP_post ((TotalWP.seq_iff first second).mp total)
  apply head.mono_post
  intro middle control middleCursor firstSteps observed source
  cases control with
  | normal => exact next middle middleCursor firstSteps observed source
  | returned value => exact early middle value middleCursor firstSteps observed source
  | fault => exact False.elim source

end Ram.LanguageCompiler.ArenaMeasured
