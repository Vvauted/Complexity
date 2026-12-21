/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Certified
import Complexity.Computability.Ram.Compiler.Language.Session.Regions
import Complexity.Language.Verification.CallEvidence

/-!
# Keeping a measured return's result and heap through local bindings

A measured block can already guarantee a postcondition on every exit.
Carry it through a trailing return and the enclosing bindings. At the
function boundary the one measured execution supplies a body price and a
callable contract restricted to that entry.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A measured return retaining its mathematical result and final heap. -/
abbrev ArenaReturnsWith {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (w limit depth : Nat)
    {Γ : List Ty} {result : Ty} (stmt : Complexity.Language.Stmt signatures Γ result)
    (entry : Complexity.Language.State Γ) (cursor last bound : Nat)
    (post : Value result → Heap → Prop) : Prop :=
  ArenaMeasured program w limit depth stmt
    (fun s ctrl final steps =>
      ∃ v, ctrl = .returned v ∧ final = last ∧ steps ≤ bound ∧ post v s.heap)
    entry cursor

namespace ArenaReturnsWith

variable {signatures : List Signature} {pg : Complexity.Language.Program signatures}
  {Γ : List Ty} {result : Ty} {entry : Complexity.Language.State Γ}
  {w limit depth cursor last bound : Nat} {post : Value result → Heap → Prop}

/-- Dropping a local preserves the actual heap. Its primitive still costs
the number of instructions emitted by the compiler. -/
theorem letPrim {τ : Ty} {value : Prim Γ τ}
    {next : Complexity.Language.Stmt signatures (τ :: Γ) result}
    (fits : PrimFits w entry.locals value)
    (rest : ArenaReturnsWith pg w limit depth next
      (Complexity.Language.State.cons (value.eval entry.locals) entry) cursor last bound post) :
    ArenaReturnsWith pg w limit depth (.letPrim value next) entry cursor last
      (primCodeSize value + bound) post := by
  refine ArenaMeasured.letPrim fits (rest.mono_post ?_)
  rintro _ _ _ _ ⟨v, rfl, rfl, le, result⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add_left le _, result⟩

/-- Fallthrough needs a safe final expression and its postcondition.
A direct return retains the block's own result. -/
theorem seq_ret {first : Complexity.Language.Stmt signatures Γ result} {value : Atom Γ result}
    {normal : Complexity.Language.State Γ → Prop}
    (block : ArenaMeasured pg w limit depth first
      (fun s ctrl final steps =>
        (ctrl.Satisfies normal (fun v t => post v t.heap) s ∧ final = last) ∧ steps ≤ bound)
      entry cursor)
    (fallthrough : ∀ s, normal s → ValueFits w (value.eval s.locals) ∧
      post (value.eval s.locals) s.heap) :
    ArenaReturnsWith pg w limit depth (.seq first (.ret value)) entry cursor last
      (bound + 2 + (2 * fieldCount result + 2)) post := by
  apply ArenaMeasured.seq
  refine block.mono_post ?_
  rintro s ctrl _ steps ⟨⟨done, rfl⟩, le⟩
  cases ctrl with
  | normal =>
    obtain ⟨fits, result⟩ := fallthrough s done
    exact ArenaMeasured.ret fits ⟨_, rfl, rfl, by omega, result⟩
  | returned v => exact ⟨v, rfl, rfl, by omega, done⟩
  | fault _ => exact False.elim done

/-- Forget only the mathematical postcondition for cost-only consumers. -/
theorem returns {stmt : Complexity.Language.Stmt signatures Γ result}
    (body : ArenaReturnsWith pg w limit depth stmt entry cursor last bound post) :
    ArenaReturns pg w limit depth stmt entry cursor last bound := by
  refine body.mono_post ?_
  rintro _ _ _ _ ⟨v, rfl, same, paid, _⟩
  exact ⟨v, rfl, same, paid⟩

/-- Use the measured source invocation as a callable fact at precisely
these arguments and this heap. No additional traversal of the body is needed. -/
theorem contract {fn : Fin signatures.length} {args : Env signatures[fn].params}
    {heap : Heap} {out : Value signatures[fn].result → Heap → Prop}
    (body : ArenaReturnsWith pg w limit depth (pg.body fn) ⟨args, heap⟩ cursor last bound out) :
    FunctionTotal pg fn (fun inputs initial => inputs = args ∧ initial = heap)
      (fun _ _ v f => out v f) := by
  obtain ⟨finish, value, _, _, execution, _, _, _, _, result⟩ :=
    ArenaMeasured.exists_returned_iff.mp body
  have call : CallEvidence pg fn args heap value finish.heap :=
    ⟨Program.eval_eq_ok_iff.mpr ⟨finish, execution, rfl⟩⟩
  refine call.total.consequence (fun _ _ input => input) ?_
  rintro _ _ _ _ _ ⟨rfl, rfl⟩
  exact result

/-- A measured call can hand the next call a represented prefix and a
common address cover, even when the stack starts above that prefix. -/
theorem execute_regions {fn : Fin signatures.length} {args : Env signatures[fn].params}
    {heap : Heap} {out : Value signatures[fn].result → Heap → Prop}
    {placement : Nat → Word w} {start : Source.State w} {H : Nat}
    (body : ArenaReturnsWith pg w H depth (pg.body fn) ⟨args, heap⟩ cursor last bound out)
    (capacity : FunctionCapacity pg fn w depth limit) (separated : H ≤ limit)
    (fits : EnvFits w args) (rooted : args.Rooted heap)
    (arena : ArenaRep placement cursor H heap start) :
    ∃ run : FunctionArenaExecution pg fn depth limit placement args heap start,
      out run.value run.heap ∧ run.cursor = last ∧
      run.result.steps ≤ LocalCompiler.Function.callSteps (programControl pg)
        (lowerFunc pg fn) (bound + 2) + 1 ∧ run.InRegions H := by
  obtain ⟨_, _, _, _, _, _, counted, same, paid⟩ :=
    ArenaMeasured.exists_returned_iff.mp body.returns
  obtain ⟨run, _, _, cursorEq, bodyEq, regions⟩ :=
    counted.execute_regions capacity separated fits rooted arena
  have result := run.evidence.post (body.contract (fn := fn)) ⟨rfl, rfl⟩
  refine ⟨run, result, cursorEq.trans same, ?_, regions⟩
  rw [run.steps_eq, bodyEq]
  exact Nat.add_le_add_right
    (LocalCompiler.Function.callSteps_mono _ _ (Nat.add_le_add_right paid 2)) 1

end ArenaReturnsWith
end Ram.LanguageCompiler
