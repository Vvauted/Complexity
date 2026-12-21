/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification

/-!
# Total correctness of a call at one entry

Use `TotalWP.call_iff` to expose the body at the actual arguments and heap.
Use `TotalWP.call_of_body` when a recursive hypothesis already verifies the
body at that entry. The continuation receives the returned value and final
heap together with the caller's locals. For a function contract covering a
domain of entries, use `TotalWP.call`.
-/

namespace Complexity.Language.TotalWP

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}
variable {program : Program signatures} {normal : State Γ → Prop}
variable {returned : Value result → State Γ → Prop} {entry : State Γ}

/-- A call is total exactly when the body returns into a total continuation.
The continuation's tail retains any assignments to the caller's outer locals. -/
theorem call_iff (fn : Fin signatures.length) (args : Args Γ signatures[fn].params)
    (continuation : Stmt signatures (signatures[fn].result :: Γ) result) :
    TotalWP program (.call fn args continuation) normal returned entry ↔
      TotalWP program (program.body fn) (fun _ => False)
        (fun v finish => TotalWP program continuation (fun s => normal s.tail)
          (fun r s => returned r s.tail) (State.cons v ⟨entry.locals, finish.heap⟩))
        ⟨args.eval entry.locals, entry.heap⟩ := by
  constructor
  · rintro ⟨_, control, run, ok⟩
    cases run with
    | callReturn callee next => exact ⟨_, _, callee, _, control, next, ok⟩
    | callFault | callMissingReturn => exact False.elim ok
  · rintro ⟨_, outcome, callee, ok⟩
    cases outcome with
    | normal | fault => exact False.elim ok
    | returned v =>
      obtain ⟨finish, control, next, post⟩ := ok
      exact ⟨finish.tail, control, .callReturn callee next, post⟩

variable {fn : Fin signatures.length} {args : Args Γ signatures[fn].params}
variable {continuation : Stmt signatures (signatures[fn].result :: Γ) result}

/-- Apply a body proof at the actual call entry. The intermediate postcondition
relates the returned value to the heap on which the continuation starts. -/
theorem call_of_body {post : Value signatures[fn].result → Heap → Prop}
    (callee : TotalWP program (program.body fn) (fun _ => False)
      (fun v s => post v s.heap) ⟨args.eval entry.locals, entry.heap⟩)
    (next : ∀ v f, post v f → TotalWP program continuation (fun s => normal s.tail)
      (fun r s => returned r s.tail) (State.cons v ⟨entry.locals, f⟩)) :
    TotalWP program (.call fn args continuation) normal returned entry :=
  (call_iff fn args continuation).mpr
    (callee.mono_post (fun _ h => h) (fun v s => next v s.heap))

end Complexity.Language.TotalWP
