/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Scope
import Complexity.Computability.Ram.Compiler.Language.Arena.Completion
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep
import Complexity.Computability.Ram.Compiler.Language.Arena.Temporary

/-!
# Resource readiness of the actual scratch worker

The source correctness proof supplies the worker's successful execution. This
module adds only word ranges and temporary capacity for that same execution;
it neither repeats termination nor supplies a separately maintained program.
Both nested scopes restore their respective entry cursors. Consequently the
worker's temporary capacity depends on the two simultaneous arrays, not on the
number of later calls to the worker.
-/

namespace Complexity.Language.Examples.Scope

open Ram.LanguageCompiler

/-- A successful inner scratch block needs exactly one temporary extent and
returns the allocator to its entry cursor. The complete local coordinates keep
all pending results; their values do not affect the allocation-only body. -/
theorem inner_ready (locals : Implementation.Source.work_scope2.Locals) (heap : Heap)
    {w limit depth cursor : Nat}
    {finish : State _}
    {control : Control .unit}
    (capacity : cursor + (Implementation.Source.work_scope2.visible locals).2.2.1 ≤ limit)
    (execution : Exec Implementation.Source.program Implementation.Source.work_scope2.Code
      ⟨Implementation.Source.work_scope2.View.symm locals, heap⟩
      finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish) :
    ArenaReady execution w limit depth cursor cursor := by
  exact ArenaReady.temporary_of_exec execution successful (Nat.two_pow_pos w) capacity

private theorem outer_ready (out : Buffer .nat) (n value : Nat) (heap : Heap)
    {w limit depth cursor : Nat} (hw : 0 < w)
    {finish : State _} {control : Control .unit}
    (outFits : out.length < 2 ^ w)
    (nFits : n < 2 ^ w) (valueFits : value < 2 ^ w)
    (capacity : cursor + 2 * n ≤ limit)
    (execution : Exec Implementation.Source.program Implementation.Source.work_scope1.Code
      ⟨Implementation.Source.work_scope1.View.symm
        (Implementation.Source.work_scope1.entry (out, n, value, ())), heap⟩
      finish control)
    (successful : control.Satisfies (fun _ => True) (fun _ _ => True) finish) :
    ArenaReady execution w limit depth cursor cursor := by
  have zeroFits : 0 < 2 ^ w := Nat.two_pow_pos w
  have outerCapacity : cursor + n ≤ limit := by omega
  have innerCapacity : cursor + n + n ≤ limit := by omega
  apply ArenaReady.scope_of_exec execution successful
  intro after outcome outer success
  refine ⟨cursor + n, ?_⟩
  arena_ready_step
  · exact valueFits
  · exact outerCapacity
  · refine ArenaReady.temporary_seq_of_exec _ success zeroFits innerCapacity ?_
    intro rest ok
    arena_ready

/-- The actual worker can be invoked at any available call depth. Its two
simultaneous temporary arrays fit in `2 * n` words, and both scopes have released
that space before the call returns. The positive word width also represents the
local completion tag; no instruction or termination budget enters the premise. -/
theorem work_ready (out : Buffer .nat) (n value : Nat) (heap : Heap)
    {w limit depth cursor : Nat} (hw : 0 < w)
    {finish : State [.buffer .nat, .nat, .nat]}
    (outRooted : out.Rooted heap) (outFits : out.length < 2 ^ w)
    (nFits : n < 2 ^ w) (valueFits : value < 2 ^ w)
    (capacity : cursor + 2 * n ≤ limit)
    (execution : Exec Implementation.Source.program Implementation.Source.workBody
      ⟨Implementation.Source.work_args out n value, heap⟩ finish (.returned ())) :
    ArenaReady execution w limit depth cursor cursor := by
  -- Kept for existing callers. Successful execution already entails safe release.
  have _ := outRooted
  refine ArenaReady.localReturn execution ?_ trivial ?_
  · simp only [Stmt.NoReturn, Implementation.Source.work_scope1.noReturn,
      Stmt.LocalReturn.store, and_self]
  intro _ completed _
  refine ArenaReady.commit completed hw (fun _ _ _ _ => trivial) ?_
  intro _ region
  exact outer_ready out n value heap hw outFits nFits valueFits capacity region trivial

end Complexity.Language.Examples.Scope
