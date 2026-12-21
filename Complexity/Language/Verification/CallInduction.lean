/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Basic
import Mathlib.Logic.Relation

/-!
# Induction on successful source invocations

`Along` makes a hypothesis available at a direct call once its successful
equation is known. The continuation uses that same result and heap.
Loop heads are reached by normally completed rounds of the same execution.
-/

namespace Complexity.Language

variable {signatures : List Signature}

/-- One step to the next guard. A false guard or a returning body ends the loop. -/
def LoopStep (program : Program signatures) {Γ : List Ty} {result : Ty}
    (guard : Stmt signatures Γ .bool) (body : Stmt signatures Γ result)
    (start next : State Γ) : Prop :=
  ∃ afterGuard, Exec program guard start afterGuard (.returned true) ∧
    Exec program body afterGuard next .normal

/-- Direct call hypotheses on a statement path. Each premise identifies
the actual successor of the current statement or observation. -/
def Along (program : Program signatures)
    (P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    {Γ : List Ty} {result : Ty} (stmt : Stmt signatures Γ result) (entry : State Γ) : Prop :=
  match stmt with
  | .skip | .assign _ _ | .write _ _ _ | .ret _ => True
  | .while guard body =>
    ∀ current, Relation.ReflTransGen (LoopStep program guard body) entry current →
      Along program P guard current ∧
        ∀ afterGuard, Exec program guard current afterGuard (.returned true) →
          Along program P body afterGuard
  | .letPrim value body =>
    Along program P body (State.cons (value.eval entry.locals) entry)
  | .read (kind := kind) buffer index body =>
    ∀ x, entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok x →
      Along program P body (State.cons (kind.toValue x) entry)
  | .readNode (kind := kind) ref body =>
    ∀ head tail, entry.heap.node? kind (ref.eval entry.locals).object = some (head, tail) →
      Along program P body (State.cons (kind.toValue head, tail) entry)
  | .consNode (kind := kind) head tail body =>
    let allocated := entry.heap.cons (kind.ofValue (head.eval entry.locals)) (tail.eval entry.locals)
    Along program P body (State.cons allocated.1 ⟨entry.locals, allocated.2⟩)
  | .slice buffer offset length body =>
    ∀ view, (buffer.eval entry.locals).slice (offset.eval entry.locals)
        (length.eval entry.locals) = .ok view →
      Along program P body (State.cons view entry)
  | .alloc (kind := kind) length initial body =>
    let allocated := entry.heap.alloc (τ := kind) (length.eval entry.locals)
      (kind.ofValue (initial.eval entry.locals))
    Along program P body (State.cons allocated.1 ⟨entry.locals, allocated.2⟩)
  | .scope body => Along program P body entry
  | .call fn args body =>
    ∀ value final, program.eval fn (args.eval entry.locals) entry.heap = Part.some (.ok value, final) →
      P fn (args.eval entry.locals) entry.heap value final ∧
        Along program P body (State.cons value ⟨entry.locals, final⟩)
  | .seq first second =>
    Along program P first entry ∧
      ∀ mid, Exec program first entry mid .normal → Along program P second mid
  | .ite condition yes no =>
    (condition.eval entry.locals = true → Along program P yes entry) ∧
      (condition.eval entry.locals = false → Along program P no entry)
  | .matchOption value noneBranch someBranch =>
    (value.eval entry.locals = none → Along program P noneBranch entry) ∧
      ∀ x, value.eval entry.locals = some x → Along program P someBranch (State.cons x entry)

/-- Restrict a motive to one slot. At that slot the two casts reduce on `rfl`. -/
def atSlot (fn : Fin signatures.length)
    (motive : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    (other : Fin signatures.length) (args : Env signatures[other].params) (heap : Heap)
    (v : Value signatures[other].result) (f : Heap) : Prop :=
  ∀ e : other = fn,
    motive (cast (congrArg (fun i => Env signatures[i].params) e) args) heap
      (cast (congrArg (fun i => Value signatures[i].result) e) v) f

/-- Native induction on finite execution gives the direct call hypotheses
for any family closed under successful invocation of each body. -/
theorem Exec.along {program : Program signatures} {Γ : List Ty} {result : Ty}
    {stmt : Stmt signatures Γ result} {entry finish : State Γ} {control : Control result}
    (execution : Exec program stmt entry finish control)
    {P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (step : ∀ fn args heap v f, program.eval fn args heap = Part.some (.ok v, f) →
      Along program P (program.body fn) ⟨args, heap⟩ → P fn args heap v f) :
    Along program P stmt entry := by
  induction execution with
  | skip | assign | write | writeFault | ret => exact True.intro
  | whileFalse test ih | whileGuardFault test ih | whileGuardMissingReturn test ih =>
    intro current reached
    rcases reached.cases_head with rfl | ⟨_, ⟨_, enabled, _⟩, _⟩
    · refine ⟨ih, ?_⟩
      intro _ enabled
      cases (enabled.deterministic test).2
    · cases (enabled.deterministic test).2
  | whileTrue test iteration _ ihTest ihBody ihRest =>
    intro current reached
    rcases reached.cases_head with rfl | ⟨_, ⟨_, enabled, normal⟩, tail⟩
    · refine ⟨ihTest, ?_⟩
      intro _ enabled
      cases (enabled.deterministic test).1
      exact ihBody
    · cases (enabled.deterministic test).1
      cases (normal.deterministic iteration).1
      rw [Along] at ihRest
      exact ihRest current tail
  | whileReturn test iteration ihTest ihBody | whileFault test iteration ihTest ihBody =>
    intro current reached
    rcases reached.cases_head with rfl | ⟨_, ⟨_, enabled, normal⟩, _⟩
    · refine ⟨ihTest, ?_⟩
      intro _ enabled
      cases (enabled.deterministic test).1
      exact ihBody
    · cases (enabled.deterministic test).1
      cases (normal.deterministic iteration).2
  | letPrim _ ih | consNode _ ih | alloc _ ih | scope _ _ ih | scopeEscape _ _ ih => exact ih
  | read loaded _ ih | slice loaded _ ih =>
    intro x same
    cases Except.ok.inj (same.symm.trans loaded)
    exact ih
  | readFault failed | sliceFault failed =>
    intro x same
    cases failed.symm.trans same
  | readNode loaded _ ih =>
    intro head tail same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans loaded))
    exact ih
  | readNodeFault missing =>
    intro head tail same
    cases missing.symm.trans same
  | seqNormal head _ ihHead ihTail =>
    refine ⟨ihHead, ?_⟩
    intro mid normal
    cases (normal.deterministic head).1
    exact ihTail
  | seqReturn head ih | seqFault head ih =>
    refine ⟨ih, ?_⟩
    intro mid normal
    cases (normal.deterministic head).2
  | iteTrue test _ ih => exact ⟨fun _ => ih, fun h => nomatch test.symm.trans h⟩
  | iteFalse test _ ih => exact ⟨fun h => (nomatch test.symm.trans h), fun _ => ih⟩
  | matchNone selected _ ih => exact ⟨fun _ => ih, fun _ h => nomatch selected.symm.trans h⟩
  | matchSome selected _ ih =>
    refine ⟨fun h => (nomatch selected.symm.trans h), ?_⟩
    intro x same
    cases Option.some.inj (same.symm.trans selected)
    exact ih
  | callReturn callee _ ihCallee ihBody =>
    intro value final success
    obtain ⟨_, actual, rfl⟩ := Program.eval_eq_ok_iff.mp success
    obtain ⟨rfl, same⟩ := actual.deterministic callee
    cases same
    exact ⟨step _ _ _ _ _ success ihCallee, ihBody⟩
  | callFault callee _ | callMissingReturn callee _ =>
    intro value final success
    obtain ⟨_, actual, _⟩ := Program.eval_eq_ok_iff.mp success
    cases (actual.deterministic callee).2

/-- Prove a property of successful calls to one selected function. The step
receives the original success and the hypotheses for reached calls. -/
theorem Program.induct_eval_at (program : Program signatures) (fn : Fin signatures.length)
    (motive : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    (step : ∀ args heap v f, program.eval fn args heap = Part.some (.ok v, f) →
      Along program (atSlot fn motive) (program.body fn) ⟨args, heap⟩ → motive args heap v f) :
    ∀ args heap v f, program.eval fn args heap = Part.some (.ok v, f) → motive args heap v f := by
  intro args heap v f success
  apply step args heap v f success
  obtain ⟨_, execution, _⟩ := Program.eval_eq_ok_iff.mp success
  refine execution.along ?_
  intro other inputs initial value final child calls same
  subst other
  exact step inputs initial value final child calls

end Complexity.Language
