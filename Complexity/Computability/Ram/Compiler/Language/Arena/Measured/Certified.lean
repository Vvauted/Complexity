/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.CallEvidence
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Space

/-!
# Source contracts on counted invocations

Both launch modes expose the source call of the actual halted result.
Apply `outcome.evidence.post specification input` for each independent
contract at that entry. The arena rules also publish the cursor and
instruction bound. A smaller represented heap region can bound physical
space even when the stack starts at a larger address.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {fn : Fin signatures.length} {w depth heapLimit : Nat} {placement : Nat → Word w}
  {args : Env signatures[fn].params} {heap : Heap} {entry : Source.State w}

/-- Recover the source call at the preloaded invocation's actual result and heap. -/
theorem FunctionExecution.evidence
    (outcome : FunctionExecution program fn heapLimit placement args heap entry) :
    CallEvidence program fn args heap outcome.value outcome.heap :=
  ⟨outcome.source⟩

/-- The call returned in the arena execution's final heap, including any new objects. -/
theorem FunctionArenaExecution.evidence
    (outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry) :
    CallEvidence program fn args heap outcome.value outcome.heap :=
  ⟨outcome.source⟩

namespace ArenaReturns

variable {cursor last bound : Nat}
  {pre : Env signatures[fn].params → Heap → Prop}
  {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}

/-- Launch at a stack base above the measured heap region. Count the initial
prefix and actual accesses, allowing an unused gap before the stack. -/
theorem execute_certified_space {H : Nat}
    (body : ArenaReturns program w H depth (program.body fn) ⟨args, heap⟩ cursor last bound)
    (specification : FunctionTotal program fn pre post)
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args heap cursor entry)
    (input : pre args heap)
    (separated : H ≤ heapLimit) (prefixArena : ArenaRep placement cursor H heap entry) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      post args heap outcome.value outcome.heap ∧ outcome.cursor = last ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound + 2) + 1 ∧
      Ram.spaceWords (lowerCode program fn) outcome.result.steps
        (LocalCompiler.Function.start (programControl program) heapLimit
          (envWords placement args) entry) (Ram.initialSegment w cursor) ≤
        H + (depth + 1) * ABI.frameSize (programControl program) := by
  obtain ⟨_, _, _, _, _, _, counted, same, paid⟩ := ArenaMeasured.exists_returned_iff.mp body
  obtain ⟨outcome, _, _, cursorEq, bodyEq, physical⟩ :=
    counted.execute_space launch separated prefixArena
  refine ⟨outcome, outcome.evidence.post specification input, cursorEq.trans same, ?_, physical⟩
  rw [outcome.steps_eq, bodyEq]
  exact Nat.add_le_add_right
    (LocalCompiler.Function.callSteps_mono _ _ (Nat.add_le_add_right paid 2)) 1

/-- At the launch's own heap limit the launch already supplies the arena proof. -/
theorem execute_certified
    (body : ArenaReturns program w heapLimit depth (program.body fn) ⟨args, heap⟩ cursor last bound)
    (specification : FunctionTotal program fn pre post)
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args heap cursor entry)
    (input : pre args heap) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      post args heap outcome.value outcome.heap ∧ outcome.cursor = last ∧
      outcome.result.steps ≤ LocalCompiler.Function.callSteps (programControl program)
        (lowerFunc program fn) (bound + 2) + 1 := by
  obtain ⟨outcome, result, same, paid, _⟩ :=
    body.execute_certified_space specification launch input le_rfl launch.arena
  exact ⟨outcome, result, same, paid⟩

end ArenaReturns
end Ram.LanguageCompiler
