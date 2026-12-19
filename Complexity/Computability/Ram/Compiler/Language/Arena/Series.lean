/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Session

/-!
# Series of preloaded arena invocations

A mathematical plan indexes arguments and expected replies. Each invocation inherits
the complete returned memory of its predecessor. Only preloaded calls are counted,
excluding the driver and argument preparation.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Typed schedule for a single program, allowing request-dependent signatures. -/
structure ArenaSeries {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (Model Request : Type) where
  slot : Request → Fin signatures.length
  args : Model → (r : Request) → Env signatures[slot r].params
  expected : Model → (r : Request) → Value signatures[slot r].result
  next : Model → Request → Model

namespace ArenaSeries

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {Model Request : Type} (plan : ArenaSeries program Model Request)
variable {w limit : Nat}

/-- Model after the scheduled updates. -/
def finish (m : Model) (rs : List Request) : Model := rs.foldl plan.next m

/-- Check each request against the model at that point. -/
def Legal (allowed : Model → Request → Prop) : Model → List Request → Prop
  | _, [] => True
  | m, r :: rs => allowed m r ∧ Legal allowed (plan.next m r) rs

/-- Independent source evaluations at successive heaps. -/
inductive Eval : Model → Heap → List Request → Heap → Prop
  | nil (m heap) : Eval m heap [] heap
  | cons {m heap r mid rs final}
      (step : program.eval (plan.slot r) (plan.args m r) heap =
        Part.some (.ok (plan.expected m r), mid))
      (rest : Eval (plan.next m r) mid rs final) :
      Eval m heap (r :: rs) final

/-- One admitted invocation from the current arena, with its typed result. -/
structure Call (m : Model) (r : Request) (current : Session.State w limit) where
  depth : Nat
  launch : FunctionArenaLaunch program (plan.slot r) depth limit current.placement
    (plan.args m r) current.heap current.cursor current.entry
  outcome : FunctionArenaExecution program (plan.slot r) depth limit current.placement
    (plan.args m r) current.heap current.entry
  returned : outcome.value = plan.expected m r

/-- Resume from the actual returned placement, cursor, heap and private memory. -/
def Call.next {plan : ArenaSeries program Model Request} {m r current}
    (call : plan.Call (w := w) (limit := limit) m r current) : Session.State w limit :=
  Session.State.ofExecution call.outcome

/-- Actual steps, distinct accessed words and maximum admitted frames, respectively. -/
inductive Run : Model → Session.State w limit → List Request → Session.State w limit →
    Nat → Finset (Word w) → Nat → Prop
  | nil (m current) : Run m current [] current 0 ∅ 0
  | cons {m current r rs final steps accesses frames}
      (call : plan.Call m r current)
      (rest : Run (plan.next m r) call.next rs final steps accesses frames) :
      Run m current (r :: rs) final (call.outcome.result.steps + steps)
        (call.outcome.heapAccesses ∪ accesses) (max (call.depth + 1) frames)

@[simp] theorem finish_nil (m : Model) : plan.finish m [] = m := rfl

@[simp] theorem finish_cons (m : Model) (r : Request) (rs : List Request) :
    plan.finish m (r :: rs) = plan.finish (plan.next m r) rs := rfl

/-- A suffix starts at the model reached by the prefix. -/
theorem finish_append (m : Model) (xs ys : List Request) :
    plan.finish m (xs ++ ys) = plan.finish (plan.finish m xs) ys :=
  List.foldl_append

variable {plan} {m : Model} {current mid final : Session.State w limit}
variable {xs ys : List Request} {s t f g : Nat} {a b : Finset (Word w)}

/-- Erase the machine evidence while retaining every source heap transition. -/
theorem Run.source (run : plan.Run m current xs final s a f) :
    plan.Eval m current.heap xs final.heap := by
  induction run with
  | nil => exact .nil _ _
  | cons call _ ih =>
    refine .cons (mid := call.outcome.heap) ?_ ih
    rw [call.outcome.source, call.returned]

/-- Join at the exact returned state, including private words and placement. -/
theorem Run.append (first : plan.Run m current xs mid s a f)
    (second : plan.Run (plan.finish m xs) mid ys final t b g) :
    plan.Run m current (xs ++ ys) final (s + t) (a ∪ b) (max f g) := by
  induction first with
  | nil => simpa using second
  | cons call _ ih =>
    rw [List.cons_append, Nat.add_assoc, Finset.union_assoc, max_assoc]
    exact .cons call (ih second)

end ArenaSeries

end Ram.LanguageCompiler
