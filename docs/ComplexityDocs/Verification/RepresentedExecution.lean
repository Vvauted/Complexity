/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.HeadOption
import Examples.Language.LinkedListViewsCompiled
import Examples.Language.BorrowedWrite

/-!
# Publish an ordinary result with an arena price

Start with the mathematical equation. In [HeadOption](##Examples.Language.HeadOption),
`headOption_correct` states it for every represented input. The conversion
`toRefines` identifies its output witness. If the source proof already
supplies `Refines`, use that proof directly.

Record the heap, returned value and cursor facts you need in an
[`ArenaObservation`](##Ram.LanguageCompiler.ArenaObservation). This is
a returning measured body with its observation available for inference.
It needs no proposed step bound. Separately infer an
[`ArenaPrice`](##Ram.LanguageCompiler.ArenaPrice) for the same function
and depth. Use `ram_source_arena_cost` for structural inference and
`ram_source_fragment_cost` to include simple buffer operations.
-/

namespace ComplexityDocs.Verification.RepresentedExecution

open Complexity.Language Ram.LanguageCompiler
section

open Complexity.Language.Examples.LinkedList

example : ArenaPrice NativeViews.Source.program NativeViews.Source.headOrId 1 := by
  fail_if_success exact isEmptyCost
  exact headOrCost

example : ArenaPrice NativeViews.Source.program NativeViews.Source.headOptionId 0 := by
  fail_if_success
    have wrong : ArenaPrice NativeViews.Source.program NativeViews.Source.headOptionId 1 :=
      headOptionCost
  ram_source_arena_cost

/-!
`price.val` bounds the core. `price.callee` includes initialization for
a nested call. `price.invocation` also includes the outer calling convention
and halt for a preloaded entry. These are three uses of one price.
-/

example (w limit : Nat) :
    FunctionArenaCostBound NativeViews.Source.program
      (NativeViews.Source.program.body NativeViews.Source.inspectAndPrependId)
      id (fun _ _ => True) w limit 2 (fun _ => inspectAndPrependCost.val + 2) :=
  inspectAndPrependCost.callee

end

/-!
`measured.publish price refinement launch input valid represented`
retains the mathematical observation and the body's postcondition at the
same halted outcome. It also gives shape extension, the initialized body
bound and the full invocation bound. The launch supplies code, stack,
placement and argument conditions. For input-dependent charges use
[`ArenaMeasured.execute_le_of_bound`](##Ram.LanguageCompiler.ArenaMeasured.execute_le_of_bound).

In [BorrowedWrite](##Examples.Language.BorrowedWrite), the physical result
is unit. The ordinary output observes a borrowed array. Use the retained
cell update to justify a later read or preserve a second view. A disjoint
view may share the underlying object. An overlapping reader needs a
separate proof that the write misses its cells.
-/

open Complexity.Language.Examples.BorrowedWrite

example {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs reader : Buffer .nat) (i v : Nat) (a b : Array Nat) {heap : Heap}
    (seen : xs.Contents heap a) (hi : i < a.size)
    (other : reader.Contents heap b) (separate : xs.Disjoint reader)
    {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Implementation.program Implementation.putId 0 limit placement
      (Implementation.put_args xs i v) heap cursor entry) :
    ∃ outcome : FunctionArenaExecution Implementation.program Implementation.putId 0 limit placement
        (Implementation.put_args xs i v) heap entry,
      outcome.heap.read xs i = .ok v ∧ reader.Contents outcome.heap b ∧
      outcome.result.steps ≤ putCost.invocation := by
  obtain ⟨outcome, _, update, _, steps⟩ := put_execute_le xs i v a seen hi launch
  fail_if_success
    clear separate
    exact ⟨outcome, update.read, update.contents_of_disjoint (by assumption) other, steps⟩
  exact ⟨outcome, update.read, update.contents_of_disjoint separate other, steps⟩

end ComplexityDocs.Verification.RepresentedExecution
