/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import ComplexityDocs.Verification.MeasuredCalls
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.TraceTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk
import Complexity.Language.Eval.Pointwise

/-!
# Measure two allocations from one source equation

`prependPair first second tail` calls `prepend second tail`, then uses the
returned root as the tail for `prepend first`. Each call allocates three
words and releases its stack frame before the caller proceeds.

[Measuring two allocating calls](ComplexityDocs/Verification/MeasuredCalls.html)
pairs each measurement with a source contract. Here the outer evaluation
already succeeded. `arena_measure from` extracts both child equations
and uses the same measurement at each actual heap and cursor.
-/

namespace ComplexityDocs.Verification.TraceMeasurement

open Complexity.Language Complexity.Language.Examples.LinkedList Ram.LanguageCompiler
open NativeConstruction ComplexityDocs.Verification.MeasuredCalls

variable {w limit cursor : Nat} {heap : Heap} {tail : Option (NodeRef .nat)}
  {first second : Nat} {values : List Nat}

/-- The source equation supplies the calls. The two heads still have
to fit, and the arena must have room for both nodes. -/
theorem pairFromSuccess {root : Option (NodeRef .nat)} {finish : Heap}
    (success : Source.program.eval Source.prependPairId (Source.prependPair_args first second tail)
      heap = Part.some (.ok root, finish))
    (positive : 0 < w) (firstFits : first < 2 ^ w) (secondFits : second < 2 ^ w)
    (room : cursor + 6 ≤ limit) :
    ArenaReturns Source.program w limit 2 (Source.program.body Source.prependPairId)
      ⟨Source.prependPair_args first second tail, heap⟩ cursor (cursor + 6) prependPairBodySteps := by
  -- The second call cannot use the original heap or cursor.
  fail_if_success arena_measure from success using [prependMeasured (heap := heap)]
  fail_if_success arena_measure from success using [prependMeasured (cursor := cursor)]
  fail_if_success
    clear firstFits
    arena_measure from success using [prependMeasured]
  arena_measure from success using [prependMeasured]
  case budget => rfl

/-!
The remaining work comparison unfolds the existing body price by
reflexivity. Both children pay for their own initialization. The
outer invocation and its initialization belong to the launch proof.

The generated source refinement supplies the equation at a represented
input. `ArenaReturns.observe` identifies the root and heap from that
equation with the measured return. The original tail can be shared.
-/

/-- Recover the list representation, final cursor and core bound together. -/
theorem pairMeasured
    (observed : (Representation.list .nat).Rel values tail heap)
    (positive : 0 < w) (firstFits : first < 2 ^ w) (secondFits : second < 2 ^ w)
    (room : cursor + 6 ≤ limit) :
    ArenaMeasured Source.program w limit 2 (Source.program.body Source.prependPairId)
      (fun finish control last steps => ∃ result, control = .returned result ∧
        last = cursor + 6 ∧ steps ≤ prependPairBodySteps ∧
        (Representation.list .nat).Rel (first :: second :: values) result finish.heap)
      ⟨Source.prependPair_args first second tail, heap⟩ cursor := by
  obtain ⟨root, finalHeap, success, contents⟩ :=
    FunctionTotal.iff_eval.mp (prependPair_refines (first, second, values) trivial)
      (Source.prependPair_args first second tail) heap ⟨rfl, rfl, observed⟩
  have actual := (FunctionTotal.of_eval_at success).wp _ _ ⟨rfl, rfl⟩
  have measured := pairFromSuccess success positive firstFits secondFits room
  apply (ArenaReturns.observe actual measured).mono_post
  rintro finish control last steps ⟨result, returned, endAt, paid, same, heapEq⟩
  refine ⟨result, returned, endAt, paid, ?_⟩
  rw [same, heapEq]
  exact contents

end ComplexityDocs.Verification.TraceMeasurement
