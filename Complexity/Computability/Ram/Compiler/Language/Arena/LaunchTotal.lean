/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionExecution

/-!
# Launching a total source function in a shared arena

`FunctionArenaLaunch.execute_total` reuses the successful execution from a
source contract. Its readiness proof can use the contract's postcondition
and must justify the specified final cursor on that execution.
-/

namespace Ram.LanguageCompiler.FunctionArenaLaunch

open Complexity.Language

/-- Publish the source postcondition and exact final cursor of one halted
invocation. The launch supplies argument ranges and the starting arena.
Readiness accounts for intermediate allocations and calls without a time budget. -/
theorem execute_total {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {w depth heapLimit cursor finalCursor : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {heap : Heap} {entry : Source.State w}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (launch : FunctionArenaLaunch program fn depth heapLimit placement args heap cursor entry)
    (specification : FunctionTotal program fn pre post) (input : pre args heap)
    (ready : ∀ {finish value} (execution : Complexity.Language.Exec program (program.body fn)
        ⟨args, heap⟩ finish (.returned value)),
      post args heap value finish.heap →
        ArenaReady execution w heapLimit depth cursor finalCursor) :
    ∃ outcome : FunctionArenaExecution program fn depth heapLimit placement args heap entry,
      post args heap outcome.value outcome.heap ∧ outcome.cursor = finalCursor := by
  obtain ⟨finish, value, execution, property⟩ := specification args heap input
  obtain ⟨outcome, returned, memory, cursorEq⟩ := (ready execution property).execute launch
  refine ⟨outcome, ?_, cursorEq⟩
  simpa only [returned, memory] using property

end Ram.LanguageCompiler.FunctionArenaLaunch
