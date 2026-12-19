/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionContract
import Examples.Language.LinkedListCompiled
import Examples.Language.TraversalCompositionCompiled

/-!
# Sharing an input across invocation proofs

[Verification](ComplexityDocs/Verification.html) ·
[Connecting source proofs to RAM](ComplexityDocs/Verification/Compilation.html)

Import `Complexity.Computability.Ram.Compiler.Language.FunctionContract`.
A preloaded `FunctionLaunch` already certifies the argument ranges, represented
input heap and machine capacities. Use `launch.execute_le total realizable cost input`
to add three independently proved facts.

* `total` establishes source termination and the postcondition under `input`.
* `realizable` checks the finite-word execution and nesting allowance.
* `cost` bounds the lowered body on a realized execution.

The result is one `FunctionExecution` with the postcondition at its returned
value and heap, and a bound on its actual steps. The bound includes the outer
call and halt. Use `run.bodySteps_le bounded` for the corresponding body bound.
For an invocation without a budget, use `FunctionRealizable.execute`.

## Two disjoint traversals

Here `input` consists of two contents observations and a separation proof.
Both the source and cost theorems require it. The default `ready` proof appends
the launch's argument ranges in parameter order, regrouping conjunctions.
Those ranges cover both lengths and the limit. Intermediate increments
still have to fit, even if the limit is small. The postcondition protects
other views disjoint from both traversals.
-/

namespace ComplexityDocs.Verification.FunctionContract

open Complexity.Language Ram.LanguageCompiler

variable {w heapLimit : Nat} {placement : Nat → Ram.Word w}
variable {heap : Heap} {entry : Ram.Source.State w}

section
open Complexity.Language.Examples.Traversal

example {xs ys : Buffer .nat} {limit : Nat} {left right : Array Nat}
    (launch : FunctionLaunch Implementation.program Implementation.boundedMapPairId 2 heapLimit
      placement (Implementation.boundedMapPair_args xs ys limit) heap entry)
    (hx : xs.Contents heap left) (hy : ys.Contents heap right)
    (leftFits : ∀ i (hi : i < left.size), left[i] + 1 < 2 ^ w)
    (rightFits : ∀ i (hi : i < right.size), right[i] + 1 < 2 ^ w) :
    xs.Disjoint ys →
    ∃ run : FunctionExecution Implementation.program Implementation.boundedMapPairId heapLimit
        placement (Implementation.boundedMapPair_args xs ys limit) heap entry,
      xs.Contents run.heap (left.map fun x => min (x + 1) limit) ∧
      ys.Contents run.heap (right.map fun x => min (x + 1) limit) ∧
      (∀ {kind : CellTy} (other : Buffer kind) (contents : Array (CellValue kind)),
        xs.Disjoint other → ys.Disjoint other →
          other.Contents heap contents → other.Contents run.heap contents) ∧
      run.result.steps ≤ boundedMapPairInvocationBound left.size right.size := by
  have total := boundedMapPair_total left right
  have realizable := boundedMapPair_realizable launch.positive left right leftFits rightFits
  have cost := boundedMapPair_costBound left right
  fail_if_success have := launch.execute_le total realizable cost ⟨hx, hy⟩
  intro separated
  obtain ⟨run, post, bounded⟩ := launch.execute_le total realizable cost ⟨hx, hy, separated⟩
  exact ⟨run, post.1, post.2.1, post.2.2, bounded⟩

/-!
## An extra arithmetic premise

The increment helper has an unconditional cost bound. Its argument fits by
construction, but adding one could overflow. Supply the missing proof with
`ready`, which receives the source input and `launch.arguments`.
-/

example {x : Nat}
    (launch : FunctionLaunch Implementation.program Implementation.incrementId 0 heapLimit
      placement (Implementation.increment_args x) heap entry) :
    x + 1 < 2 ^ w →
    ∃ run : FunctionExecution Implementation.program Implementation.incrementId heapLimit
        placement (Implementation.increment_args x) heap entry,
      run.value = x + 1 ∧ run.heap = heap ∧
      run.result.steps ≤ Ram.LocalCompiler.Function.callSteps
        (programControl Implementation.program)
        (lowerFunc Implementation.program Implementation.incrementId) 10 + 1 := by
  fail_if_success
    have := launch.execute_le increment_total increment_realizable increment_costBound trivial
  intro sumFits
  obtain ⟨run, post, bounded⟩ := launch.execute_le increment_total increment_realizable
    increment_costBound trivial (ready := fun _ _ => sumFits)
  exact ⟨run, post.1, post.2, bounded⟩

end

/-!
## Reusing an extra premise for cost

The [linked-list sum](##Examples.Language.LinkedListCompiled) requires a
contents observation for totality. Both machine proofs need the observation
and the same arithmetic range. Supply that range once in `ready`.
If the cost precondition differs from both, `priced` receives the source and
feasibility premises in that order. For example, `(priced := fun h _ => h.1)`
selects the first conjunct of the source input.
-/

open Complexity.Language.Examples.LinkedList in
example {root : Option (NodeRef .nat)} {initial : Nat} {values : List Nat}
    (launch : FunctionLaunch Native.program Native.sumFromId 2 heapLimit placement
      (Native.Source.sumFrom_args root initial) heap entry)
    (observed : NodeRef.Contents heap root values) (fits : initial + values.sum < 2 ^ w) :
    ∃ run : FunctionExecution Native.program Native.sumFromId heapLimit placement
        (Native.Source.sumFrom_args root initial) heap entry,
      run.value = initial + values.sum ∧ run.heap = heap ∧
      run.result.steps ≤ sumFromInvocationBound initial values := by
  obtain ⟨run, post, bounded⟩ := launch.execute_le (sumFrom_total values)
    (sumFrom_realizable launch.positive values) (sumFrom_costBound launch.positive values)
    observed (ready := fun input _ => ⟨input, fits⟩)
  exact ⟨run, post.1, post.2, bounded⟩

end ComplexityDocs.Verification.FunctionContract
