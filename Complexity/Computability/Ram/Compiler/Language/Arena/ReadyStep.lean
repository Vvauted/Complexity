/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Realization
import Complexity.Language.Eval.Locals.LocalReturn
import Complexity.Language.Heap.Frame
import Complexity.Language.Heap.Allocation

/-!
# Following a successful arena execution through local bindings

The optional result of a local block is available at the end of its
actual execution. A final store reads the fallback only on the unfinished
path. Its range obligation can be discharged using the result in either
case. The structural steps below preserve the indices of that execution.
-/

namespace Complexity.Language.Heap

/-- Success of a read on a fresh object already justifies its index. -/
theorem read_alloc_value {heap : Heap} {τ : CellTy} {length index : Nat}
    {initial value : CellValue τ}
    (read : (heap.alloc length initial).2.read (heap.alloc length initial).1 index = .ok value) :
    value = initial := by
  obtain ⟨_, _, _, bound, _⟩ := read_eq_ok_iff.mp read
  exact Except.ok.inj (read.symm.trans (heap.read_alloc initial bound))

end Complexity.Language.Heap

namespace Complexity.Language

/-- A successful read statement already checked the local index. Composing
this fact with the descriptor's word bound discharges the index word check
before entering the read callback. -/
theorem Exec.read_index_lt_length {signatures : List Signature} {program : Program signatures}
    {Γ : List Ty} {result : Ty} {kind : CellTy} {buffer : Atom Γ (.buffer kind)}
    {index : Atom Γ .nat} {next : Stmt signatures (kind.toTy :: Γ) result}
    {entry finish : State Γ} {control : Control result}
    (execution : Exec program (.read buffer index next) entry finish control)
    (success : control.Satisfies (fun _ => True) (fun _ _ => True) finish) :
    index.eval entry.locals < (buffer.eval entry.locals).length := by
  cases execution with
  | read loaded _ =>
    obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp loaded
    exact bound
  | readFault _ => exact False.elim success

end Complexity.Language

namespace Ram.LanguageCompiler.ArenaReady

open Complexity.Language

/-- A stored result skips the assignment and an absent result performs
it. In both cases the range of the resulting payload suffices. The tag
bound covers the branch that constructs a new `some`. -/
theorem resume_store_of_result {signatures : List Signature} {Γ : List Ty}
    {program : Complexity.Language.Program signatures} {result τ : Ty}
    {pending : Var Γ (.option τ)} {fallback : Atom Γ τ}
    {entry finish : Complexity.Language.State Γ} {w limit depth cursor : Nat}
    {value : Value τ}
    (execution : Complexity.Language.Exec program
      (Stmt.LocalReturn.resume (.var pending) (Stmt.LocalReturn.store pending fallback))
      entry finish (.normal : Control result))
    (positive : 0 < w) (fits : ValueFits w (τ := τ) value)
    (saved : finish.locals.get pending = some value) :
    ArenaReady execution w limit depth cursor cursor := by
  cases execution with
  | matchNone selected body =>
      cases body
      apply ArenaReady.matchNone (selected := selected) (body := .assign _ _ _)
      refine .assign _ _ _ ⟨Nat.one_lt_two_pow (Nat.ne_of_gt positive), ?_⟩
      simp only [State.locals_set, Env.get_set_self, Prim.eval, Option.some.injEq] at saved
      rw [saved]
      exact fits
  | matchSome selected body =>
      cases body
      apply ArenaReady.matchSome (selected := selected) (body := .skip _) _ (.skip _)
      rw [Option.some.inj (selected.symm.trans saved)]
      exact fits

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Γ : List Ty} {result : Ty} {entry finish : Complexity.Language.State Γ}
variable {control : Control result} {w limit depth cursor finalCursor : Nat}

/-- When a reserved result slot is empty the remainder runs at the same
state and cursor. This does not apply to a completed branch. -/
theorem resume_empty {τ : Ty} {pending : Atom Γ (.option τ)}
    {next : Complexity.Language.Stmt signatures Γ result}
    (execution : Complexity.Language.Exec program (Stmt.LocalReturn.resume pending next)
      entry finish control)
    (empty : pending.eval entry.locals = none)
    (ready : ∀ rest : Complexity.Language.Exec program next entry finish control,
      ArenaReady rest w limit depth cursor finalCursor) :
    ArenaReady execution w limit depth cursor finalCursor := by
  cases execution with
  | matchNone selected body => exact .matchNone (selected := selected) (ready body)
  | matchSome selected _ => cases empty.symm.trans selected

/-- Check the actual loaded value and its continuation together. The
successful execution supplies the index safety and heap read. -/
theorem read_then {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}
    {next : Complexity.Language.Stmt signatures (kind.toTy :: Γ) result}
    (execution : Complexity.Language.Exec program (.read buffer index next) entry finish control)
    (success : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (indexFits : index.eval entry.locals < 2 ^ w)
    (ready : ∀ value : CellValue kind,
      entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value →
      ∀ after, ∀ rest : Complexity.Language.Exec program next
        (Complexity.Language.State.cons (kind.toValue value) entry) after control,
      control.Satisfies (fun _ => True) (fun _ _ => True) after →
      ValueFits w (kind.toValue value) ∧ ArenaReady rest w limit depth cursor finalCursor) :
    ArenaReady execution w limit depth cursor finalCursor := by
  cases execution with
  | read loaded body =>
      obtain ⟨fits, tail⟩ := ready _ loaded _ body (by cases control <;> exact success)
      exact .read (loaded := loaded) bufferFits indexFits fits tail
  | readFault _ => exact False.elim success

/-- An assignment must complete normally. Its continuation sees the
updated binding without a cursor change, even when it returns early. -/
theorem assign_then {τ : Ty} {target : Var Γ τ} {value : Prim Γ τ}
    {next : Complexity.Language.Stmt signatures Γ result}
    (execution : Complexity.Language.Exec program (.seq (.assign target value) next)
      entry finish control)
    (fits : PrimFits w entry.locals value)
    (ready : ∀ tail : Complexity.Language.Exec program next
        (entry.set target (value.eval entry.locals)) finish control,
      ArenaReady tail w limit depth cursor finalCursor) :
    ArenaReady execution w limit depth cursor finalCursor := by
  cases execution with
  | seqNormal head tail =>
      cases head
      exact .seqNormal (.assign _ _ _ fits) (ready tail)
  | seqReturn head | seqFault head => cases head

/-- A write leaves the cursor unchanged. The suffix sees the actual new
heap and the same locals. No proof of the write is required a second time. -/
theorem write_then {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}
    {value : Atom Γ kind.toTy} {next : Complexity.Language.Stmt signatures Γ result}
    (execution : Complexity.Language.Exec program (.seq (.write buffer index value) next)
      entry finish control)
    (success : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (indexFits : index.eval entry.locals < 2 ^ w)
    (valueFits : ValueFits w (value.eval entry.locals))
    (ready : ∀ heap, entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
        (kind.ofValue (value.eval entry.locals)) = .ok heap →
      ∀ rest : Complexity.Language.Exec program next ⟨entry.locals, heap⟩ finish control,
        ArenaReady rest w limit depth cursor finalCursor) :
    ArenaReady execution w limit depth cursor finalCursor := by
  cases execution with
  | seqNormal head tail =>
      cases head with
      | write written =>
          exact .seqNormal (.write (written := written) bufferFits indexFits valueFits)
            (ready _ written tail)
  | seqReturn head => cases head
  | seqFault _ => exact False.elim success

end Ram.LanguageCompiler.ArenaReady

namespace Ram.LanguageCompiler

open Lean Meta Elab Tactic

/-- Both Boolean encodings fit every positive word width. -/
theorem ValueFits.bool_of_pos {w : Nat} (b : Bool) (hw : 0 < w) :
    ValueFits w (τ := .bool) b := by
  cases b
  · exact Nat.two_pow_pos w
  · exact Nat.one_lt_two_pow (Nat.ne_of_gt hw)

private def beginsWith (stmt : Lean.Expr) (kind : Lean.Name) : MetaM Bool := do
  let_expr Complexity.Language.Stmt.seq _ _ _ head _ := stmt | return false
  return (← whnf head).isAppOf kind

/-- Continue through a write, or substitute a fresh cell's known value.
An arbitrary loaded value needs a separate range proof. -/
private def followAccess : TacticM Unit := withMainContext do
  let .forallE _ _ next _ := (← getMainTarget).consumeMData | failure
  let .forallE _ fact rest _ := next.consumeMData | failure
  let_expr Eq _ lhs _ := fact | failure
  let mut remaining := rest
  while remaining.isForall do remaining := remaining.bindingBody!
  let ready := remaining.isAppOf ``ArenaReady
  if ready && lhs.isAppOf ``Complexity.Language.Heap.write then
    evalTactic (← `(tactic| intro _ _ _))
  else if remaining.isAppOf ``And && lhs.isAppOf ``Complexity.Language.Heap.read then
    evalTactic (← `(tactic| (
      intro cell loaded _ _ _
      have same := Complexity.Language.Heap.read_alloc_value loaded
      subst cell)))
  else
    failure

/-- Follow one binding, branch, memory access or terminal statement of
a known execution. Supply the middle cursor of a normal sequence unless
the first statement is a write or an assignment. Both goals retain the actual state. -/
syntax "arena_ready_step" (" (" &"middle" " := " term ")")? : tactic

elab_rules : tactic
  | `(tactic| arena_ready_step $[(middle := $cursor)]?) => withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    if target.isForall then return ← followAccess
    let_expr ArenaReady _ _ _ _ stmt _ _ ctrl execution _ _ _ _ _ := target
      | throwError "arena_ready_step expects readiness of an actual execution"
    let stmt ← whnf stmt
    let e ← Term.exprToSyntax execution
    if let some next := cursor then
      unless stmt.isAppOf ``Complexity.Language.Stmt.seq &&
          (← whnf ctrl).isAppOf ``Complexity.Language.Control.normal do
        throwError "an intermediate cursor requires a normally completed sequence"
      evalTactic (← `(tactic| (
        cases ($e)
        rename_i head tail
        apply ArenaReady.seqNormal (head := head) (tail := tail) (middleCursor := $next))))
    else if stmt.isAppOf ``Complexity.Language.Stmt.alloc then
      evalTactic (← `(tactic| cases ($e); rename_i tail; apply ArenaReady.alloc (body := tail)))
    else if stmt.isAppOf ``Complexity.Language.Stmt.letPrim then
      evalTactic (← `(tactic| cases ($e); rename_i tail; apply ArenaReady.letPrim (body := tail)))
    else if stmt.isAppOf ``Complexity.Language.Stmt.ite then
      evalTactic (← `(tactic| (
        cases ($e)
        case' iteFalse test tail => apply ArenaReady.iteFalse (test := test) (body := tail)
        case' iteTrue test tail => apply ArenaReady.iteTrue (test := test) (body := tail))))
    else if stmt.isAppOf ``Complexity.Language.Stmt.matchOption then
      evalTactic (← `(tactic| apply ArenaReady.resume_empty $e rfl; intro))
    else if stmt.isAppOf ``Complexity.Language.Stmt.read then
      evalTactic (← `(tactic| first
        | refine ArenaReady.read_then $e (by first | trivial | assumption) (by assumption)
            (Nat.lt_trans (Complexity.Language.Exec.read_index_lt_length $e
              (by first | trivial | assumption)) (by assumption)) ?_
        | apply ArenaReady.read_then $e (by first | trivial | assumption)))
    else if ← beginsWith stmt ``Complexity.Language.Stmt.assign then
      evalTactic (← `(tactic| (
        apply ArenaReady.assign_then $e
        case' ready => intro)))
    else if ← beginsWith stmt ``Complexity.Language.Stmt.write then
      evalTactic (← `(tactic| apply ArenaReady.write_then $e (by first | trivial | assumption)))
    else if stmt.isAppOf ``Complexity.Language.Stmt.skip then
      evalTactic (← `(tactic| cases ($e); exact ArenaReady.skip _))
    else if stmt.isAppOf ``Complexity.Language.Stmt.assign then
      evalTactic (← `(tactic| cases ($e); apply ArenaReady.assign))
    else if stmt.isAppOf ``Complexity.Language.Stmt.ret then
      evalTactic (← `(tactic| cases ($e); apply ArenaReady.ret))
    else if stmt.isAppOf ``Complexity.Language.Stmt.seq then
      throwError "use arena_ready_step (middle := cursor) on a normal sequence"
    else
      throwError "unsupported arena statement: {stmt}"

/-- Follow the known execution until a nontrivial check is needed.
This pass can split conjunctions of range conditions. It pauses on
unrecognized control, missing capacity and reads with no established range. -/
macro "arena_ready" : tactic =>
  `(tactic| repeat' first
    | arena_ready_step
    | assumption
    | exact True.intro
    | exact ValueFits.bool_of_pos _ (by assumption)
    | exact Nat.two_pow_pos _
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption))
    | apply And.intro)

end Ram.LanguageCompiler
