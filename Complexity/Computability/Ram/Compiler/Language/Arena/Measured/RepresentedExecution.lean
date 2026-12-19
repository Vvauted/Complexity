/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionExecution
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionPrice
import Complexity.Language.RepresentedEquations

/-!
# Observing a represented result and its invocation cost

The body observation is independent of a proposed price. Its public arguments
mention only the final heap, value and cursor. This keeps the observation
available for inference when publishing a call. The representation can
observe a borrowed argument in the reached heap even if the result is unit.
-/

universe u v

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature}

/-- A measured function body returning with a specific heap, result and
cursor relation. This abbreviates the existing returning postcondition and
does not put a price premise into the source proof. -/
abbrev ArenaObservation (program : Complexity.Language.Program signatures)
    (fn : Fin signatures.length) (w heapLimit depth : Nat)
    (args : Env signatures[fn].params) (heap : Heap) (cursor : Nat)
    (P : Heap → Value signatures[fn].result → Nat → Prop) : Prop :=
  ArenaMeasured program w heapLimit depth (program.body fn)
    (fun finish control last _ =>
      ∃ value, control = .returned value ∧ P finish.heap value last)
    ⟨args, heap⟩ cursor

/-- Publish a uniform price and an ordinary source contract for the same
measured body. Both posts can refer to the reached heap. -/
theorem ArenaObservation.execute
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {w heapLimit depth cursor : Nat}
    {args : Env signatures[fn].params} {heap : Heap}
    {P : Heap → Value signatures[fn].result → Nat → Prop}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {placement : Nat → Word w} {entry : Source.State w}
    (measured : ArenaObservation program fn w heapLimit depth args heap cursor P)
    (price : ArenaPrice program fn depth)
    (specification : FunctionTotal program fn pre post)
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args heap cursor entry)
    (input : pre args heap) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      post args heap outcome.value outcome.heap ∧
      P outcome.heap outcome.value outcome.cursor ∧
      heap.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ price.val + 2 ∧ outcome.result.steps ≤ price.invocation := by
  obtain ⟨outcome, observed, result, rest⟩ :=
    ArenaMeasured.execute_le (P := P) measured (price.core _) specification launch input
  exact ⟨outcome, result, observed, rest⟩

/-- Apply an independent refinement and price to the same measured,
preloaded invocation. The result has its representation at the actual
final heap. Shape extension alone conveys no mutable content equality. -/
theorem ArenaObservation.publish {α : Type u} {β : α → Type v}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {representation : FunctionRepresentation α β signatures[fn]}
    {pre : α → Prop} {f : (x : α) → β x}
    {w heapLimit depth cursor : Nat}
    {args : Env signatures[fn].params} {heap : Heap}
    {P : Heap → Value signatures[fn].result → Nat → Prop}
    {placement : Nat → Word w} {entry : Source.State w}
    (measured : ArenaObservation program fn w heapLimit depth args heap cursor P)
    (price : ArenaPrice program fn depth)
    (refinement : RepresentedFunction.Refines program fn representation pre f)
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args heap cursor entry)
    (x : α) (valid : pre x) (input : representation.input.Rel x args heap) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      representation.post x args heap outcome.value outcome.heap (f x) ∧
      P outcome.heap outcome.value outcome.cursor ∧
      heap.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ price.val + 2 ∧ outcome.result.steps ≤ price.invocation :=
  measured.execute price (refinement x valid) launch input

end Ram.LanguageCompiler
