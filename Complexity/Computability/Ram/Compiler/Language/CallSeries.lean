/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution

/-!
# A history of consecutive compiled invocations

The host supplies new arguments at each preloaded function boundary.
The next entry retains the entire data state of the halted call, including
private stack contents. The source heap and application model advance
with it. Placement and the heap limit are fixed across calls.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- A model-indexed interface to a fixed compiled entry point. Budget
and launch evidence belong to the transition proof. -/
structure CallSeries {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length)
    (α : Type) where
  args : Nat → α → Env signatures[fn].params
  valid : α → Heap → Prop
  post : Nat → α → Heap → Value signatures[fn].result → α → Heap → Nat → Prop

namespace CallSeries

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {α : Type} {w limit : Nat} {placement : Nat → Word w}

/-- A linked prefix of actual runner outcomes. The total projections
`models`, `heaps` and `entries` have meaning through `count`. Calls,
targets and prices are specified only at indices below `count`. -/
structure History (plan : CallSeries program fn α) (limit : Nat) (placement : Nat → Word w)
    (count : Nat) (initial : α) (heap : Heap) (entry : Source.State w) where
  models : Nat → α
  heaps : Nat → Heap
  entries : Nat → Source.State w
  targets : Nat → Ram.State w
  steps : Nat → Nat
  initial_model : models 0 = initial
  initial_heap : heaps 0 = heap
  initial_entry : entries 0 = entry
  valid : ∀ i, i ≤ count → plan.valid (models i) (heaps i)
  memory : ∀ i, i ≤ count → HeapRep placement limit (heaps i) (entries i)
  call : ∀ i, i < count → FunctionExecution program fn limit placement
    (plan.args i (models i)) (heaps i) (entries i)
  heap_eq : ∀ i hi, (call i hi).heap = heaps (i + 1)
  target_eq : ∀ i hi, (call i hi).result.state = targets i
  steps_eq : ∀ i hi, (call i hi).result.steps = steps i
  resumed : ∀ i, i < count → entries (i + 1) = Source.State.ofRam (targets i)
  post : ∀ i hi, plan.post i (models i) (heaps i) (call i hi).value
    (models (i + 1)) (heaps (i + 1)) (steps i)

variable {count : Nat} {initial : α} {heap : Heap} {entry : Source.State w}
    {plan : CallSeries program fn α}

/-- A single transition with the unchanged preloaded invocation boundary. -/
def Advances (plan : CallSeries program fn α) (limit : Nat) (placement : Nat → Word w)
    (count : Nat) : Prop :=
  ∀ i, i < count → ∀ model h e, plan.valid model h → HeapRep placement limit h e →
    ∃ result : FunctionExecution program fn limit placement (plan.args i model) h e,
    ∃ next, plan.valid next result.heap ∧
      plan.post i model h result.value next result.heap result.result.steps

/-- A transition that also certifies a property of the selected execution.
The property can depend on the index, model, heap and actual entry state. -/
def AdvancesWith (plan : CallSeries program fn α) (limit : Nat) (placement : Nat → Word w)
    (count : Nat) (keep : ∀ i model h e,
      FunctionExecution program fn limit placement (plan.args i model) h e → Prop) : Prop :=
  ∀ i, i < count → ∀ model h e, plan.valid model h → HeapRep placement limit h e →
    ∃ result : FunctionExecution program fn limit placement (plan.args i model) h e,
    ∃ next, plan.valid next result.heap ∧
      plan.post i model h result.value next result.heap result.result.steps ∧
      keep i model h e result

/-- Select each outcome once for the next state, charge and additional proof.
The proof applies directly to `history.call`, including when restricted by
`History.take` to a shorter prefix. -/
theorem exists_history_with (plan : CallSeries program fn α)
    {keep : ∀ i model h e,
      FunctionExecution program fn limit placement (plan.args i model) h e → Prop}
    (start : plan.valid initial heap) (memory : HeapRep placement limit heap entry)
    (advance : plan.AdvancesWith limit placement count keep) :
    ∃ history : plan.History limit placement count initial heap entry,
      ∀ i hi, keep i (history.models i) (history.heaps i) (history.entries i)
        (history.call i hi) := by
  classical
  let Data := { s : α × Heap × Source.State w //
    plan.valid s.1 s.2.1 ∧ HeapRep placement limit s.2.1 s.2.2 }
  let first : Data := ⟨(initial, heap, entry), start, memory⟩
  let invoke (i : Nat) (hi : i < count) (s : Data) :=
    advance i hi s.val.1 s.val.2.1 s.val.2.2 s.property.1 s.property.2
  let run (i : Nat) (hi : i < count) (s : Data) := Classical.choose (invoke i hi s)
  let model (i : Nat) (hi : i < count) (s : Data) :=
    Classical.choose (Classical.choose_spec (invoke i hi s))
  have facts (i : Nat) (hi : i < count) (s : Data) :
      plan.valid (model i hi s) (run i hi s).heap ∧
      plan.post i s.val.1 s.val.2.1 (run i hi s).value (model i hi s)
        (run i hi s).heap (run i hi s).result.steps ∧
      keep i s.val.1 s.val.2.1 s.val.2.2 (run i hi s) :=
    Classical.choose_spec (Classical.choose_spec (invoke i hi s))
  let next (i : Nat) (hi : i < count) (s : Data) : Data :=
    ⟨(model i hi s, (run i hi s).heap, (run i hi s).nextEntry),
      (facts i hi s).1, (run i hi s).memory⟩
  let step (i : Nat) (s : Data) := if hi : i < count then next i hi s else s
  let states : Nat → Data := Nat.rec first step
  have state_eq (i : Nat) (hi : i < count) : states (i + 1) = next i hi (states i) := by
    change step i (states i) = _
    exact dif_pos hi
  let result (i : Nat) : RunResult (Ram.State w) :=
    if hi : i < count then (run i hi (states i)).result else ⟨Ram.State.initial [], 0, .halted⟩
  have result_eq (i : Nat) (hi : i < count) :
      result i = (run i hi (states i)).result := dif_pos hi
  exact ⟨{
    models := fun i => (states i).val.1
    heaps := fun i => (states i).val.2.1
    entries := fun i => (states i).val.2.2
    targets := fun i => (result i).state
    steps := fun i => (result i).steps
    initial_model := rfl
    initial_heap := rfl
    initial_entry := rfl
    valid := fun i _ => (states i).property.1
    memory := fun i _ => (states i).property.2
    call := fun i hi => run i hi (states i)
    heap_eq := fun i hi => by rw [state_eq i hi]
    target_eq := fun i hi => by rw [result_eq i hi]
    steps_eq := fun i hi => by rw [result_eq i hi]
    resumed := fun i hi => by rw [state_eq i hi, result_eq i hi]; rfl
    post := fun i hi => by
      rw [state_eq i hi, result_eq i hi]
      exact (facts i hi (states i)).2.1
  }, fun i hi => (facts i hi (states i)).2.2⟩

/-- Construct all prefix states when the transition needs only the model
postcondition. No additional property of the execution is required. -/
theorem exists_history (plan : CallSeries program fn α)
    (start : plan.valid initial heap) (memory : HeapRep placement limit heap entry)
    (advance : plan.Advances limit placement count) :
    Nonempty (plan.History limit placement count initial heap entry) := by
  have trivialAdvance : plan.AdvancesWith limit placement count (fun _ _ _ _ _ => True) := by
    intro i hi model h e valid represented
    obtain ⟨result, next, preserved, post⟩ := advance i hi model h e valid represented
    exact ⟨result, next, preserved, post, trivial⟩
  obtain ⟨history, _⟩ := plan.exists_history_with start memory trivialAdvance
  exact ⟨history⟩

namespace History

variable (history : plan.History limit placement count initial heap entry)

/-- Source semantics of the selected return on the current heap. -/
theorem source (i : Nat) (hi : i < count) :
    program.eval fn (plan.args i (history.models i)) (history.heaps i) =
      Part.some (.ok (history.call i hi).value, history.heaps (i + 1)) := by
  rw [← history.heap_eq i hi]
  exact (history.call i hi).source

/-- Runner equation for the same call with the history's total projections. -/
theorem run (i : Nat) (hi : i < count) :
    LocalCompiler.Function.runUntil (programControl program) (lowerProgram program) fn.val
        (contextSize signatures[fn].params) limit
        (envWords placement (plan.args i (history.models i))) (history.entries i) =
      some ⟨history.targets i, history.steps i, .halted⟩ := by
  rw [← history.target_eq i hi, ← history.steps_eq i hi]
  exact (history.call i hi).run_halted

/-- The actual returned fields encode the same value seen in `post`. -/
theorem returned (i : Nat) (hi : i < count) :
    LocalCompiler.Function.returnedValues (fieldCount signatures[fn].result) (history.targets i) =
      valueWords placement (history.call i hi).value := by
  rw [← history.target_eq i hi]
  exact (history.call i hi).returned

/-- Even the shortest successful invocation includes the final halt. -/
theorem steps_pos (i : Nat) (hi : i < count) : 0 < history.steps i := by
  rw [← history.steps_eq i hi, (history.call i hi).steps_eq]
  exact Nat.succ_pos _

/-- Reuse the very same invocations for a shorter prefix. All total
projections remain definitionally unchanged. -/
def take (history : plan.History limit placement count initial heap entry) {n : Nat} (le : n ≤ count) :
    plan.History limit placement n initial heap entry where
  models := history.models
  heaps := history.heaps
  entries := history.entries
  targets := history.targets
  steps := history.steps
  initial_model := history.initial_model
  initial_heap := history.initial_heap
  initial_entry := history.initial_entry
  valid i hi := history.valid i (hi.trans le)
  memory i hi := history.memory i (hi.trans le)
  call i hi := history.call i (Nat.lt_of_lt_of_le hi le)
  heap_eq i hi := history.heap_eq i (Nat.lt_of_lt_of_le hi le)
  target_eq i hi := history.target_eq i (Nat.lt_of_lt_of_le hi le)
  steps_eq i hi := history.steps_eq i (Nat.lt_of_lt_of_le hi le)
  resumed i hi := history.resumed i (Nat.lt_of_lt_of_le hi le)
  post i hi := history.post i (Nat.lt_of_lt_of_le hi le)

end History

end CallSeries

end Ram.LanguageCompiler
