/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Call

/-!
# Resuming source totality after a measured call

The caller's total execution and the imported measurement agree on the
callee by determinism. The continuation therefore inherits the caller's
postconditions at the measured return value and heap.
-/

namespace Complexity.Language.TotalWP

/-- Recover continuation totality at an actual returning execution of the callee. -/
theorem continuation_of_callOfEq
    {signatures : List Signature} {program : Program signatures}
    {fn : Fin signatures.length} {signature : Signature}
    (same : signatures[fn] = signature)
    {Γ : List Ty} {result : Ty} {args : Args Γ signature.params}
    {continuation : Stmt signatures (signature.result :: Γ) result}
    {entry : State Γ} {normal : State Γ → Prop} {returned : Value result → State Γ → Prop}
    {finish : State signature.params} {value : Value signature.result}
    (total : TotalWP program (Stmt.callOfEq fn same args continuation) normal returned entry)
    (actual : Exec program
      (cast (congrArg (fun s => Stmt signatures s.params s.result) same) (program.body fn))
      (entry.enter (args.eval entry.locals)) finish (.returned value)) :
    TotalWP program continuation (fun s => normal s.tail) (fun r s => returned r s.tail)
      (State.cons value (entry.restore finish)) := by
  cases same
  obtain ⟨_, _, execution, satisfied⟩ := total
  cases execution with
  | callReturn callee body =>
    obtain ⟨rfl, eq⟩ := actual.deterministic callee
    cases eq
    refine ⟨_, _, body, ?_⟩
    cases ‹Control result› <;> exact satisfied
  | callFault | callMissingReturn => exact False.elim satisfied

end Complexity.Language.TotalWP

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

/-- Resume the caller's source proof at the measured callee's result and heap.
The cursor, observations and charge are those of the supplied measurement. -/
theorem call_measured_imported_of_total
    {source target : List Signature}
    {sourceProgram : Complexity.Language.Program source}
    {targetProgram : Complexity.Language.Program target} {map : SignatureMap source target}
    (embedded : sourceProgram.Embeds map targetProgram)
    {fn : Fin source.length} {signature : Signature}
    (same : source[fn] = signature)
    {w heapLimit depth cursor : Nat} {Γ : List Ty} {result : Ty}
    {args : Args Γ signature.params}
    {continuation : Complexity.Language.Stmt target (signature.result :: Γ) result}
    {entry : Complexity.Language.State Γ}
    {P : Complexity.Language.State signature.params → Value signature.result → Nat → Nat → Prop}
    {normal : Complexity.Language.State Γ → Prop}
    {returned : Value result → Complexity.Language.State Γ → Prop}
    (total : TotalWP targetProgram
      (Complexity.Language.Stmt.callOfEq (map.toFun fn)
        ((map.signature_eq fn).trans same) args continuation) normal returned entry)
    (arguments : EnvFits w (args.eval entry.locals))
    (measured : ArenaMeasured sourceProgram w heapLimit depth
      (cast (congrArg (fun s => Complexity.Language.Stmt source s.params s.result) same)
        (sourceProgram.body fn))
      (fun finish control finalCursor coreSteps =>
        ∃ value, control = .returned value ∧ P finish value finalCursor coreSteps)
      (entry.enter (args.eval entry.locals)) cursor)
    {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
    (body : ∀ finish value calleeCursor coreSteps,
      P finish value calleeCursor coreSteps → ValueFits w value →
      TotalWP targetProgram continuation (fun s => normal s.tail) (fun r s => returned r s.tail)
        (Complexity.Language.State.cons value (entry.restore finish)) →
      ArenaMeasured targetProgram w heapLimit (depth + 1) continuation
        (fun finish control finalCursor tailSteps => post finish.tail control finalCursor
          (callCost targetProgram (map.toFun fn) (coreSteps + 2) + tailSteps))
        (Complexity.Language.State.cons value (entry.restore finish)) calleeCursor) :
    ArenaMeasured targetProgram w heapLimit (depth + 1)
      (Complexity.Language.Stmt.callOfEq (map.toFun fn)
        ((map.signature_eq fn).trans same) args continuation) post entry cursor := by
  cases same
  obtain ⟨finish, value, calleeCursor, coreSteps, execution, ready, cost, observed⟩ :=
    exists_returned_iff.mp measured
  have linked : Complexity.Language.Exec targetProgram (map.body targetProgram fn)
      (entry.enter (args.eval entry.locals)) finish (.returned value) := by
    rw [embedded fn]
    exact execution.renameCalls embedded
  have resumed := TotalWP.continuation_of_callOfEq (map.signature_eq fn)
    (args := args) (continuation := continuation) total linked
  exact call_exact_imported embedded (fn := fn) rfl (args := args) (entry := entry)
    (continuation := continuation) (callee := execution) (calleeReady := ready) arguments cost
    (body finish value calleeCursor coreSteps observed ready.outcome_fits resumed)

end Ram.LanguageCompiler.ArenaMeasured
