/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Input
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedInput

/-!
# How much of a preloaded arena must we count?

[Measured returns](ComplexityDocs/Verification/ArenaReturns.html) ·
[Temporary storage](ComplexityDocs/Verification/Temporary.html)

For a natural array, reserve address zero for the allocator and one word
per input element, even if the function reads only a short interval.
Use `ArenaRep.at_cursor` to restrict the initial representation and
`MeasuredFootprint.of_returns` to reuse a body measured at that limit.
The standard layout places even an empty array at address one.
-/

namespace ComplexityDocs.Verification.ReservedInput

open Complexity.Language Complexity.Program Ram.LanguageCompiler

variable {β : Type*} [Output β] {program : Complexity.Program (Array Nat) β}
  {xs : Array Nat} {w depth cost last : Nat}

example (admitted : width 0 xs ≤ w)
    (body : ArenaReturns program.source w (xs.size + 1) depth (program.source.body program.fn)
      ⟨program.args xs, Input.heap xs⟩ (xs.size + 1) last cost) :
    program.MeasuredFootprint xs w depth cost (xs.size + 1) := by
  have arena := RamInput.arena xs w (width_base admitted)
  refine MeasuredFootprint.of_returns arena.cursor_le (arena.at_cursor ?_) body
  intro id _ _ _
  exact (Nat.mod_le 1 (2 ^ w)).trans arena.cursor_pos

/-!
The heap prefix must include the initial reservation and end at or below
the actual stack base. Increasing the step budget cannot relax either bound.
-/

example : ¬ program.MeasuredFootprint xs w depth cost xs.size :=
  fun measured => Nat.not_succ_le_self xs.size measured.input.cursor_le

example : ¬ program.MeasuredFootprint xs w depth cost
    (Ram.LanguageCompiler.ArrayFunction.heapLimit w + 1) :=
  fun measured => Nat.not_succ_le_self _ measured.separated

/-!
## Why check an empty object's base?

Keep the ordinary empty input heap and move its sole object's base to
address two. The cursor still reads one. Every stored cell lies below
the cursor because there are no cells. Yet the endpoint required by
`Source.ArrayAt` is two, so a limit of one fails.
-/

private def shifted : Nat → Ram.Word 3 := fun _ => 2

example :
    ArenaRep shifted 1 4 (Input.heap (#[] : Array Nat)) (RamInput.entry (#[] : Array Nat) 3) ∧
    ¬ ArenaRep shifted 1 1 (Input.heap (#[] : Array Nat)) (RamInput.entry (#[] : Array Nat) 3) := by
  have original := RamInput.arena (#[] : Array Nat) 3 (by decide)
  have onlyEmpty : ∀ {id : Nat} {obj : HeapObject},
      (Input.heap (#[] : Array Nat)).objects[id]? = some obj → obj = .buffer .nat #[] := by
    intro id obj found
    have bound : id < 1 := (Array.getElem?_eq_some_iff.mp found).choose
    obtain rfl : id = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    exact Option.some.inj found.symm
  have size : (heapObjectWords shifted (.buffer .nat #[])).size = 0 :=
    heapObjectWords_buffer_size shifted _
  have length : (heapObjectWords shifted (.buffer .nat #[])).toList.length = 0 :=
    Array.length_toList.trans size
  constructor
  · refine ⟨⟨?_, original.heapRep.fit, ?_, original.heapRep.backward⟩,
      original.cursor_pos, original.cursor_le, original.limit_lt, original.cursor_eq, ?_⟩
    · intro id obj found
      obtain rfl := onlyEmpty found
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [length]
        exact (by decide : 2 ≤ 8)
      · intro i h
        rw [length] at h
        exact (Nat.not_lt_zero i h).elim
      · rw [length]
        exact (by decide : 2 ≤ 4)
    · intro id other obj otherObj found _ _ i h
      obtain rfl := onlyEmpty found
      rw [size] at h
      exact (Nat.not_lt_zero i h).elim
    · intro id obj found i h
      obtain rfl := onlyEmpty found
      rw [size] at h
      exact (Nat.not_lt_zero i h).elim
  · intro small
    have endpoint := (small.heapRep.stored (id := 0) (object := .buffer .nat #[]) rfl).2
    rw [length] at endpoint
    exact (by decide : ¬ 2 ≤ 1) endpoint

/-!
## The final cursor does not measure temporary storage

This function allocates one word and returns from inside a scope.
The cursor is one both before and after the call. Two words suffice
for the heap, and a measurement with only one word is impossible.
-/

private def scratchBody : Stmt [⟨[.unit], .unit⟩] [.unit] .unit :=
  .scope (.alloc (kind := .nat) (.nat 1) (.nat 0) (.ret .unit))

private def scratch : Complexity.Program Unit Unit where
  signatures := [⟨[.unit], .unit⟩]
  source := ⟨Fin.cases scratchBody (fun i => Fin.elim0 i)⟩
  fn := ⟨0, by decide⟩
  signature := rfl

example : (∃ steps, scratch.MeasuredFootprint () 3 0 steps 2) ∧
    ∀ steps, ¬ scratch.MeasuredFootprint () 3 0 steps 1 := by
  constructor
  · have run : ∃ finish, ∃ execution : Exec scratch.source scratchBody
        ⟨Input.args (), Input.heap ()⟩ finish (.returned ()),
        ArenaReady execution 3 2 0 1 1 := by
      refine ⟨_, .scope (.alloc (.ret _ _)) ?safe,
        .scope (safe := ?safe) (.alloc (Nat.two_pow_pos 3) le_rfl (.ret _ _ trivial))⟩
      exact ⟨RamInput.rooted (), trivial⟩
    obtain ⟨finish, execution, ready⟩ := run
    obtain ⟨steps, counted⟩ := ready.exists_cost
    have body : ArenaReturns scratch.source 3 2 0 scratchBody
        ⟨Input.args (), Input.heap ()⟩ 1 1 steps :=
      ⟨finish, _, 1, steps, execution, ready, counted, (), rfl, rfl, le_rfl⟩
    have arena := RamInput.arena () 3 (by decide)
    refine ⟨steps, MeasuredFootprint.of_returns (by decide)
      (arena.restrict_limit (by decide) (by decide) ?_) body⟩
    intro id obj found
    change Input.emptyHeap.objects[id]? = some obj at found
    simp [Input.emptyHeap] at found
  · intro steps small
    obtain ⟨_, _, _, _, _, ready, _⟩ := small.body
    cases ready with
    | scope allocated =>
      cases allocated with
      | alloc _ capacity _ => exact (by decide : ¬ 2 ≤ 1) capacity

/-!
These are body measurements. To apply `MeasuredFootprint.runsWithin`,
also prove the input width and function capacity at the real stack base.
The resulting bound includes the entry frame and active callees. Input
preparation is outside the invocation. The bound counts physical words
and does not determine exact reachable live storage.
-/

end ComplexityDocs.Verification.ReservedInput
