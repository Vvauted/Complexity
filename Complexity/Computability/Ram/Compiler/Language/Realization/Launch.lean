/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionContract
import Complexity.Computability.Ram.Compiler.Language.Realization.Finite

/-!
# Launching a range-preserving program

Source totality supplies a successful execution, including its heap accesses.
The launch supplies the initial word ranges. Independent bounds on nesting and
body cost then apply to the same invocation.
-/

namespace Ram.LanguageCompiler.FunctionLaunch

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {fn : Fin signatures.length} {w depth heapLimit : Nat} {placement : Nat → Word w}
variable {args : Env signatures[fn].params} {initialHeap : Heap} {entry : Source.State w}
variable {pre depthPre costPre : Env signatures[fn].params → Heap → Prop}
variable {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
variable {depthBound bound : Env signatures[fn].params → Heap → Nat}

/-- Execute a function whose entire program preserves word ranges. The default
`nested` and `priced` proofs reuse the source input or discharge `True`. The cost
proof can also reuse the depth premise. Supply `capacity` when the depth bound
differs from the launch allowance. All three obligations concern only this input.
The instruction bound includes the outer call and halt. The invocation and
capacity are retained at the launch allowance, even for a smaller depth bound. -/
theorem execute_le_within_of_rangePreserving
    (launch : FunctionLaunch program fn depth heapLimit placement args initialHeap entry)
    (specification : FunctionTotal program fn pre post)
    (bodies : ∀ f, RangePreserving w (program.body f))
    (nesting : FunctionDepthBound program fn depthPre depthBound)
    (timeBound : FunctionCostBound program fn costPre bound)
    (input : pre args initialHeap)
    (nested : pre args initialHeap → depthPre args initialHeap := by
      intro h
      first | exact @h | exact True.intro)
    (priced : pre args initialHeap → depthPre args initialHeap → costPre args initialHeap := by
      intro h hd
      first | exact @h | exact @hd | exact True.intro)
    (capacity : pre args initialHeap → depthPre args initialHeap →
        depthBound args initialHeap ≤ depth := by
      intro _ _
      exact Nat.le_refl _) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initialHeap entry,
      post args initialHeap outcome.value outcome.heap ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound args initialHeap) + 1 ∧
      outcome.Within depth := by
  -- Restrict the depth certificate to inputs that fit this launch's stack.
  have checked : FunctionDepthBound program fn
      (fun xs heap => depthPre xs heap ∧ depthBound xs heap ≤ depth) depthBound :=
    fun xs heap h => nesting xs heap h.1
  have realizable := FunctionRealizable.of_rangePreserving_depth (depth := depth)
    launch.positive bodies specification checked (fun _ _ _ h => h.2)
  have hd := nested input
  exact launch.execute_le_within specification realizable timeBound input
    (fun h fits => ⟨h, ⟨hd, capacity h hd⟩, fits, launch.memory.heapFits⟩)
    (fun h _ => priced h hd)

/-- The postcondition and instruction bound from `execute_le_within_of_rangePreserving`,
without retaining the evidence at the launch depth. -/
theorem execute_le_of_rangePreserving
    (launch : FunctionLaunch program fn depth heapLimit placement args initialHeap entry)
    (specification : FunctionTotal program fn pre post)
    (bodies : ∀ f, RangePreserving w (program.body f))
    (nesting : FunctionDepthBound program fn depthPre depthBound)
    (timeBound : FunctionCostBound program fn costPre bound)
    (input : pre args initialHeap)
    (nested : pre args initialHeap → depthPre args initialHeap := by
      intro h
      first | exact @h | exact True.intro)
    (priced : pre args initialHeap → depthPre args initialHeap → costPre args initialHeap := by
      intro h hd
      first | exact @h | exact @hd | exact True.intro)
    (capacity : pre args initialHeap → depthPre args initialHeap →
        depthBound args initialHeap ≤ depth := by
      intro _ _
      exact Nat.le_refl _) :
    ∃ outcome : FunctionExecution program fn heapLimit placement args initialHeap entry,
      post args initialHeap outcome.value outcome.heap ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound args initialHeap) + 1 := by
  obtain ⟨outcome, property, bounded, _⟩ :=
    launch.execute_le_within_of_rangePreserving specification bodies nesting timeBound
      input nested priced capacity
  exact ⟨outcome, property, bounded⟩

end Ram.LanguageCompiler.FunctionLaunch
