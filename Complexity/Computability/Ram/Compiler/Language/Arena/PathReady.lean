/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep

/-!
# Fixed-cursor readiness along successful paths

A path proof leaves the final state and control abstract until applied to an
execution. The rules expose typed values and equations at the current heap
without asking for another proof of execution or a proposed time bound.
-/

namespace Complexity.Language.Heap

/-- A successful heap read certifies the index within the accessed view. -/
theorem read_index_lt_length {heap : Heap} {kind : CellTy} {xs : Buffer kind}
    {i : Nat} {v : CellValue kind} (loaded : heap.read xs i = .ok v) : i < xs.length := by
  obtain ⟨_, _, _, bound, _⟩ := read_eq_ok_iff.mp loaded
  exact bound

end Complexity.Language.Heap

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Every successful execution from this entry is ready at the given
width, limit and depth and ends at the initial cursor. This implication
does not establish termination or exclude faults. -/
def PathReady {signatures : List Signature} (program : Complexity.Language.Program signatures)
    (w limit depth : Nat) {Γ : List Ty} {result : Ty}
    (stmt : Complexity.Language.Stmt signatures Γ result)
    (entry : Complexity.Language.State Γ) (cursor : Nat) : Prop :=
  ∀ {finish control} (e : Complexity.Language.Exec program stmt entry finish control),
    control.Satisfies (fun _ => True) (fun _ _ => True) finish →
    ArenaReady e w limit depth cursor cursor

namespace PathReady

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w limit depth cursor : Nat} {Γ : List Ty} {result τ : Ty}
variable {entry finish : Complexity.Language.State Γ} {control : Control result}
variable {stmt next : Complexity.Language.Stmt signatures Γ result}

/-- Apply a path certificate to the supplied execution, retaining its outcome. -/
theorem at_exec (e : Complexity.Language.Exec program stmt entry finish control)
    (success : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (ready : PathReady program w limit depth stmt entry cursor) :
    ArenaReady e w limit depth cursor cursor :=
  ready e success

theorem skip : PathReady program w limit depth (.skip (result := result)) entry cursor := by
  intro finish control e _
  cases e
  exact .skip _

theorem ret {value : Atom Γ result} (fits : ValueFits w (value.eval entry.locals)) :
    PathReady program w limit depth (.ret value) entry cursor := by
  intro finish control e _
  cases e
  exact .ret _ _ fits

theorem assign {target : Var Γ τ} {value : Prim Γ τ} (fits : PrimFits w entry.locals value) :
    PathReady program w limit depth (.assign (result := result) target value) entry cursor := by
  intro finish control e _
  cases e
  exact .assign _ _ _ fits

theorem seq_assign {target : Var Γ τ} {value : Prim Γ τ} (fits : PrimFits w entry.locals value)
    (ready : PathReady program w limit depth next (entry.set target (value.eval entry.locals))
      cursor) :
    PathReady program w limit depth (.seq (.assign target value) next) entry cursor := by
  intro finish control e success
  exact ArenaReady.assign_then e fits fun tail => ready tail success

theorem letPrim {value : Prim Γ τ} {body : Complexity.Language.Stmt signatures (τ :: Γ) result}
    (fits : PrimFits w entry.locals value)
    (ready : PathReady program w limit depth body (entry.cons (value.eval entry.locals)) cursor) :
    PathReady program w limit depth (.letPrim value body) entry cursor := by
  intro finish control e success
  cases e with
  | letPrim tail => exact .letPrim fits (ready tail (by cases control <;> exact success))

/-- Each arm may use its own guard equation, including to rule out an impossible path. -/
theorem ite {condition : Atom Γ .bool} {yes no : Complexity.Language.Stmt signatures Γ result}
    (onTrue : condition.eval entry.locals = true →
      PathReady program w limit depth yes entry cursor)
    (onFalse : condition.eval entry.locals = false →
      PathReady program w limit depth no entry cursor) :
    PathReady program w limit depth (.ite condition yes no) entry cursor := by
  intro finish control e success
  cases e with
  | iteTrue test body => exact .iteTrue (test := test) (onTrue test body success)
  | iteFalse test body => exact .iteFalse (test := test) (onFalse test body success)

variable {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}

/-- The successful load supplies the index bound. Its exact equation is
available for both the payload range and the continuation. -/
theorem read {body : Complexity.Language.Stmt signatures (kind.toTy :: Γ) result}
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (ready : ∀ z : CellValue kind,
      entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok z →
      ValueFits w (kind.toValue z) ∧
        PathReady program w limit depth body (entry.cons (kind.toValue z)) cursor) :
    PathReady program w limit depth (.read buffer index body) entry cursor := by
  intro finish control e success
  apply ArenaReady.read_then e success bufferFits
    (Nat.lt_trans (Complexity.Language.Exec.read_index_lt_length e success) bufferFits)
  intro z loaded after tail ok
  obtain ⟨fits, rest⟩ := ready z loaded
  exact ⟨fits, rest tail ok⟩

variable {value : Atom Γ kind.toTy}

theorem write (bufferFits : ValueFits w (buffer.eval entry.locals))
    (valueFits : ValueFits w (value.eval entry.locals)) :
    PathReady program w limit depth (.write (result := result) buffer index value) entry cursor := by
  intro finish control e success
  cases e with
  | write written =>
    obtain ⟨_, _, _, bound, _⟩ := Heap.write_eq_ok_iff.mp written
    exact .write (written := written) bufferFits (Nat.lt_trans bound bufferFits) valueFits
  | writeFault _ => exact False.elim success

/-- A successful store determines the heap for the suffix. The equation
remains available to justify any preservation or alias reasoning. -/
theorem seq_write (bufferFits : ValueFits w (buffer.eval entry.locals))
    (valueFits : ValueFits w (value.eval entry.locals))
    (ready : ∀ heap, entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
        (kind.ofValue (value.eval entry.locals)) = .ok heap →
      PathReady program w limit depth next ⟨entry.locals, heap⟩ cursor) :
    PathReady program w limit depth (.seq (.write buffer index value) next) entry cursor := by
  intro finish control e success
  cases e with
  | seqNormal head tail =>
    refine .seqNormal (tail := tail) (write bufferFits valueFits head trivial) ?_
    cases head with
    | write written => exact ready _ written tail success
  | seqReturn head => cases head
  | seqFault _ => exact False.elim success

end PathReady
end Ram.LanguageCompiler
