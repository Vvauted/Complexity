/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.LinkedList
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RepresentedExecution
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.Arena.CostTactic

/-!
# Projecting an optional head from a represented pair

The input already contains the optional decomposition. The match copies fields
without reading the tail node or reserving storage.
-/

namespace Complexity.Language.Examples.LinkedList

open Ram.LanguageCompiler

/-- The generated correspondence transports the ordinary projection equation. -/
theorem headOption_correct :
    RepresentedFunction.Total NativeViews.program NativeViews.headOptionId
      NativeViews.headOption_representation (fun _ => True)
      (fun parts result => result = parts.map Prod.fst) :=
  NativeViews.headOption_refines.of_math (fun parts _ => headOption_eq parts)

/-- Uniform body bound including the option join and its field copies. -/
def headOptionCost : ArenaPrice NativeViews.Source.program NativeViews.Source.headOptionId 0 := by
  ram_source_arena_cost

/-- Both tag paths return with the original heap and arena cursor. Even the
absent case needs a positive word width for the generated tag test. -/
theorem headOption_measured {w heapLimit cursor : Nat}
    (parts : Option (Nat × Option (NodeRef .nat))) (heap : Heap)
    (positive : 0 < w) (arguments : EnvFits w (NativeViews.Source.headOption_args parts)) :
    ArenaObservation NativeViews.Source.program NativeViews.Source.headOptionId
      w heapLimit 0 (NativeViews.Source.headOption_args parts) heap cursor
      (fun finalHeap _ last => finalHeap = heap ∧ last = cursor) := by
  cases parts <;> ram_source_arena_step

/-- The halted invocation projects the mathematical head even when the list
tail has a heap-dependent representation. Its input is preloaded. -/
theorem headOption_execute_le {w heapLimit cursor : Nat} {placement : Nat → Ram.Word w}
    (parts : Option (Nat × List Nat)) (physical : Option (Nat × Option (NodeRef .nat)))
    {heap : Heap} {entry : Ram.Source.State w}
    (observed : (Representation.nat.prod (Representation.list .nat)).option.Rel
      parts physical heap)
    (launch : FunctionArenaLaunch NativeViews.Source.program NativeViews.Source.headOptionId
      0 heapLimit placement (NativeViews.Source.headOption_args physical) heap cursor entry) :
    ∃ outcome : FunctionArenaExecution NativeViews.Source.program NativeViews.Source.headOptionId
        0 heapLimit placement (NativeViews.Source.headOption_args physical) heap entry,
      outcome.value = parts.map Prod.fst ∧ outcome.heap = heap ∧ outcome.cursor = cursor ∧
      outcome.bodySteps ≤ headOptionCost.val + 2 ∧
      outcome.result.steps ≤ headOptionCost.invocation := by
  obtain ⟨outcome, result, ⟨heapEq, cursorEq⟩, _, bounds⟩ :=
    (headOption_measured physical heap launch.positive launch.arguments).publish headOptionCost
      headOption_correct.toRefines launch parts trivial observed
  exact ⟨outcome, (Representation.option_refl_iff (τ := .nat)).mp result, heapEq, cursorEq, bounds⟩

-- A valid outer tag cannot compensate for an oversized head.
example (w : Nat) :
    ¬ EnvFits w (NativeViews.Source.headOption_args (some (2 ^ w, none))) := by
  intro arguments
  exact Nat.lt_irrefl _ (show 2 ^ w < 2 ^ w from (arguments .here).2.1)

end Complexity.Language.Examples.LinkedList
