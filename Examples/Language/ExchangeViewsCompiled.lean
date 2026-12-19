/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ExchangeViews

/-!
# Reuse a borrowed writer twice on the same arena

The two saved words come from the input heap. After each call the source
proof resumes at its actual result. Both invocations share the same child
depth. Their instruction bounds compose with the two reads and return.
-/

namespace Complexity.Language.Examples.BorrowedWrite

open Ram.LanguageCompiler

/-- The same imported certificate prices both calls. -/
def exchangeCost : ArenaPrice Pair.program Pair.exchangeId 1 := by
  ram_source_fragment_cost [putCost.callee via Pair.imports.Implementation.embedding]

/-- The cursor is restored even when the second write targets a cell
inside the first view. The two saved values come from the old heap. -/
theorem exchange_measured {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {xs ys : Buffer .nat} {i j : Nat}
    {heap : Heap} {a b : Array Nat} (left : xs.Contents heap a) (hi : i < a.size)
    (right : ys.Contents heap b) (hj : j < b.size)
    (memory : HeapRep placement limit heap entry)
    (xFit : xs.length < 2 ^ w) (yFit : ys.length < 2 ^ w) :
    ArenaObservation Pair.program Pair.exchangeId w limit 1
      (Pair.exchange_args xs ys i j) heap cursor (fun _ _ last => last = cursor) := by
  have total := FunctionTotal.wp (exchange_total a b) (Pair.exchange_args xs ys i j) heap
    ⟨left, hi, right, hj⟩
  ram_source_arena_walk using total as atCall
  ram_source_arena_call measured using (put_measured left hi xFit (by assumption))
    carrying atCall as seen, tailTotal via Pair.imports.Implementation.embedding
  rcases seen with ⟨rfl, _, changed⟩
  obtain ⟨current, inside⟩ := changed.contents_after_at right hj
  ram_source_arena_call measured using (put_measured current inside yFit (by assumption))
    carrying tailTotal as updated, doneTotal via Pair.imports.Implementation.embedding
  rcases updated with ⟨rfl, _⟩
  ram_source_arena_walk using doneTotal as returned

/-- Both complete array observations, the two reads and the precise
frame describe the invocation whose steps are bounded here. -/
theorem exchange_execute_le {w limit cursor : Nat} {placement : Nat → Ram.Word w}
    (xs ys : Buffer .nat) (i j : Nat) (a b : Array Nat) {heap : Heap}
    (input : observedPair a b xs ys i j heap) {entry : Ram.Source.State w}
    (launch : FunctionArenaLaunch Pair.program Pair.exchangeId 1 limit placement
      (Pair.exchange_args xs ys i j) heap cursor entry) :
    ∃ outcome : FunctionArenaExecution Pair.program Pair.exchangeId 1 limit placement
        (Pair.exchange_args xs ys i j) heap entry,
      exchanged a b xs ys i j heap outcome.value outcome.heap ∧
      outcome.cursor = cursor ∧ heap.ShapeExtends outcome.heap ∧
      outcome.bodySteps ≤ exchangeCost.val + 2 ∧ outcome.result.steps ≤ exchangeCost.invocation := by
  obtain ⟨left, hi, right, hj⟩ := input
  obtain ⟨xFit, yFit⟩ : xs.length < 2 ^ w ∧ ys.length < 2 ^ w := by
    ram_arguments using launch.arguments
  exact (exchange_measured left hi right hj launch.arena.heapRep xFit yFit).execute
    exchangeCost (exchange_total a b) launch ⟨left, hi, right, hj⟩

end Complexity.Language.Examples.BorrowedWrite
