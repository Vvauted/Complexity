/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap

/-!
# Continuing after a heap-preserving helper

Use `view_pure_call` after `mvcgen` exposes the helper's precondition and
its equations for the result and final heap.
-/

namespace Complexity.Language

/-- It suffices to prove the continuation at the result and heap specified by the helper. -/
theorem pureCallStep {α : Type} {pre : Prop} {result : α} {h : Heap} {K : α → Heap → Prop}
    (ready : pre) (next : K result h) :
    pre ∧ ∀ (v : α) (finish : Heap), v = result → finish = h → K v finish := by
  refine ⟨ready, ?_⟩
  intro v finish hv hf
  rw [hv, hf]
  exact next

end Complexity.Language

open Complexity.Language in
/-- Discharge a definitionally true or locally known precondition and leave
`K result h`. Both equations must be supplied by the helper's postcondition. -/
macro "view_pure_call" : tactic =>
  `(tactic| first
    | (refine pureCallStep ?_ ?_
       first | exact True.intro | assumption)
    | fail "expected a known precondition and equations for the result and final heap")
