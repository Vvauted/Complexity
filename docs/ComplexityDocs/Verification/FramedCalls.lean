import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedContract
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume
import Complexity.Language.Heap.Automation

/-!
# Passing a borrowed view to a second call

A single slot clears a true flag. Its contract supplies a new snapshot
and a frame. Both siblings use the same depth and cursor. The caller
returns 9, so even a unit-valued callee leaves a literal range check.
-/

namespace ComplexityDocs.FramedCalls

open Complexity.Language Ram.LanguageCompiler

private abbrev slots : List Signature := [⟨[.buffer .bool], .unit⟩]

private abbrev slot : Fin slots.length := ⟨0, by decide⟩

private def clearBoth : Stmt slots [.buffer .bool, .buffer .bool] .nat :=
  .call slot (.cons (.var .here) .nil)
    (.call slot (.cons (.var (.there (.there .here))) .nil) (.ret (.nat 9)))

variable {p : Program slots} {w d k limit cursor b : Nat}
  {x y : Buffer .bool} {h : Heap}
  (clear : FixedContract p w d slot
    (fun a heap => (a.get .here : Buffer .bool).Contents heap #[true])
    (fun a heap => (a.get .here : Buffer .bool).Contents heap #[true])
    (fun a heap => (a.get .here : Buffer .bool).Contents heap #[true])
    (fun a heap _ finish => (a.get .here : Buffer .bool).Contents finish #[false] ∧
      (a.get .here : Buffer .bool).PreservesOutside heap finish)
    (fun _ _ => b))
  (hx : x.Contents h #[true]) (hy : y.Contents h #[true])
  (sx : x.length < 2 ^ w) (sy : y.length < 2 ^ w)
  (sep : y.Disjoint x) (width : 9 < 2 ^ w) (room : d ≤ k)

include clear hx hy sx sy sep width room

/-- Project the frame, orient separation and supply the initial snapshot. -/
private theorem manual :
    ArenaReturns p w limit (k + 1) clearBoth ⟨.cons x (.cons y .empty), h⟩ cursor cursor
      (callCost p slot b + (callCost p slot b + 4)) := by
  arena_invoke_fixed contract clear
  arena_resume as u mid post fits
  have saved : y.Contents mid #[true] := Buffer.PreservesOutside.contents post.2 sep.symm hy
  arena_invoke_fixed contract clear
  arena_resume

/-- One named fact suffices for all three input predicates. -/
private theorem previous :
    ArenaReturns p w limit (k + 1) clearBoth ⟨.cons x (.cons y .empty), h⟩ cursor cursor
      (callCost p slot b + (callCost p slot b + 4)) := by
  arena_invoke_fixed contract clear
  arena_resume as u mid post fits
  have saved : y.Contents mid #[true] := by heap_frame
  arena_invoke_fixed contract clear
  arena_resume

/-- Use `as` to name the result, intermediate heap, postcondition and range.
The next invocation searches the frame for each determined input.
If a premise remains, solve it before invoking the next sibling. -/
private theorem framed :
    ArenaReturns p w limit (k + 1) clearBoth ⟨.cons x (.cons y .empty), h⟩ cursor cursor
      (callCost p slot b + (callCost p slot b + 4)) := by
  arena_call contract clear as u mid post fits
  arena_call contract clear

-- Withhold separation until the new heap is visible. A cleared flag
-- contradicts the original observation even though its handle survives.
omit sep in
private theorem needsSeparation (supply : Unit → y.Disjoint x) :
    ArenaReturns p w limit (k + 1) clearBoth ⟨.cons x (.cons y .empty), h⟩ cursor cursor
      (callCost p slot b + (callCost p slot b + 4)) := by
  arena_call contract clear as u mid post fits
  fail_if_success have : mid = h := by assumption
  have changed : mid ≠ h := by
    intro eq
    subst mid
    have bad : (#[true] : Array Bool) = #[false] := hx.unique post.1
    exact (by decide : (#[true] : Array Bool) ≠ #[false]) bad
  fail_if_success (clear supply; have : y.Contents mid #[true] := by heap_frame)
  arena_call contract clear
  guard_target = y.Contents mid #[true]
  exact Buffer.PreservesOutside.contents post.2 (supply ()).symm hy
  exact Buffer.PreservesOutside.contents post.2 (supply ()).symm hy
  exact Buffer.PreservesOutside.contents post.2 (supply ()).symm hy

-- Delay both witnesses so Lean checks the exact residual obligations.
omit width room in
private theorem residual (depthOk : Unit → d ≤ k) (literalOk : Unit → 9 < 2 ^ w) :
    ArenaReturns p w limit (k + 1) clearBoth ⟨.cons x (.cons y .empty), h⟩ cursor cursor
      (callCost p slot b + (callCost p slot b + 4)) := by
  arena_call contract clear as u mid post fits
  guard_target = d ≤ k
  exact depthOk ()
  arena_call contract clear
  guard_target = d ≤ k
  exact depthOk ()
  guard_target = 9 < 2 ^ w
  exact literalOk ()

-- The return costs four. This compares envelopes only.
omit clear hx hy sx sy sep width room in
private theorem shortPrice (p : Program slots) (b : Nat) :
    ¬ callCost p slot b + (callCost p slot b + 4) ≤
      callCost p slot b + (callCost p slot b + 3) := by omega

end ComplexityDocs.FramedCalls
