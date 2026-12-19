/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Loop
import Examples.Language.SuffixAutomaton.Machine.Price
import Examples.Language.SuffixAutomaton.Machine.Ready
import Complexity.Computability.Ram.Compiler.Language.Arena.Space

/-! # Halted execution and physical space for a suffix automaton extension -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


variable {xs : Buffer .nat} {h : Heap} {a out : Table} {last f b next i r : Nat}
    {w limit cursor : Nat}

theorem measured (ext : Extension a last f b out next i r) (obs : xs.Contents h a)
    (width : 4*xs.length+4 < 2^w) :
    ArenaMeasured SAM.program w limit 0 Code
      (fun finish ctrl final steps =>
        (ctrl.Satisfies (fun _ => False) (answer xs out next) finish ∧ final = cursor) ∧
        steps ≤ loopPrice i r) (entry xs last f b f 0 h) cursor := by
  have room := ext.capacity
  have size := obs.size_eq
  have fits : f < 2^w := by omega
  have pos := ext.positive.trans ext.old
  have positive : 0 < w := by
    cases w with
    | zero => simp only [pow_zero] at width; omega
    | succ => omega
  refine (certificate xs ext).measured testPrice bodyPrice (initial ext obs) ?_ ?_
  · rintro n s (⟨_, _, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _⟩) _ _ test <;> arena_ready
  · rintro n s (⟨_, _, p, q, _, _, rfl, seen, walk, _⟩ | ⟨_, rfl, seen, _⟩)
    · obtain ⟨hp, hq⟩ := walk.positions pos
      exact bodyReady seen ext.old ext.binary hp.le hq width
    · exact bodyReady seen ext.old ext.binary le_rfl pos width

/-- Choose the entire bound before seeing the input, width or layout. -/
def corePrice (i r : Nat) : { bound : Nat // ∀ {w limit cursor : Nat}
    {xs : Buffer .nat} {h : Heap} {a out : Table} {last f b next : Nat},
    Extension a last f b out next i r → xs.Contents h a → 4*xs.length+4 < 2^w →
    ArenaReturns SAM.program w limit 0 SAM.extendBody
      ⟨SAM.extend_args xs last f b, h⟩ cursor cursor bound } := ⟨_, by
  intro w limit cursor xs h a out last f b next ext obs width
  have room := ext.capacity
  have size := obs.size_eq
  have fits : f < 2^w := by omega
  exact ArenaReturns.letPrim fits (ArenaReturns.letPrim (Nat.two_pow_pos w)
    (ArenaReturns.seq_ret (normal := fun _ => False) (returned := answer xs out next)
      (bound := loopPrice i r) (measured ext obs width) (fun _ bad => False.elim bad)))⟩

/-- Include both initialization instructions, invocation and halt. -/
def price (i r : Nat) :=
  Ram.LocalCompiler.Function.callSteps (programControl SAM.program)
    (lowerFunc SAM.program SAM.extendId) ((corePrice i r).val + 2) + 1

def perChange := testPrice.val + bodyPrice.val + 10

theorem price_affine (i r : Nat) : price i r = perChange * (i+r) + price 0 0 := by
  simp only [price, Ram.LocalCompiler.Function.callSteps_eq, corePrice,
    loopPrice, RankedLoop.bound, perChange, Nat.mul_add, Nat.mul_zero]
  omega

/-- One physical entry frame plus the preloaded prefix, including the table.
The actual machine may reserve a larger heap before its stack. -/
theorem execute {placement : Nat → Ram.Word w} {start : Ram.Source.State w}
    (ext : Extension a last f b out next i r) (obs : xs.Contents h a)
    (width : 4*xs.length+4 < 2^w)
    (launch : FunctionArenaLaunch SAM.program SAM.extendId 0 limit placement
      (SAM.extend_args xs last f b) h cursor start)
    (prefixArena : ArenaRep placement cursor cursor h start) :
    ∃ run : FunctionArenaExecution SAM.program SAM.extendId 0 limit placement
        (SAM.extend_args xs last f b) h start,
      run.value = next ∧ xs.Contents run.heap out ∧ run.cursor = cursor ∧
      run.result.steps ≤ price i r ∧
      Ram.spaceWords (lowerCode SAM.program SAM.extendId) run.result.steps
        (Ram.LocalCompiler.Function.start (programControl SAM.program) limit
          (envWords placement (SAM.extend_args xs last f b)) start) (Ram.initialSegment w cursor) ≤
        cursor + Ram.ABI.frameSize (programControl SAM.program) := by
  have cost := (corePrice i r).property (limit := cursor) (cursor := cursor) ext obs width
  obtain ⟨finish, value, final, steps, ex, ready, counted, same, paid⟩ :=
    ArenaMeasured.exists_returned_iff.mp cost
  have total := FunctionTotal.wp (extend_total ext) (SAM.extend_args xs last f b) h
    ⟨obs, rfl, rfl, rfl⟩
  have result : value = next ∧ xs.Contents finish.heap out := total.postcondition ex
  obtain ⟨run, ret, heap, finalEq, bodyEq, physical⟩ :=
    counted.execute_space launch launch.arena.cursor_le prefixArena
  refine ⟨run, ret.trans result.1, heap.symm ▸ result.2, finalEq.trans same, ?_, ?_⟩
  · rw [run.steps_eq, bodyEq]
    exact Nat.add_le_add_right
      (Ram.LocalCompiler.Function.callSteps_mono _ _ (Nat.add_le_add_right paid 2)) 1
  · simpa only [Nat.zero_add, Nat.one_mul] using physical

/-- A third symbol could address the next row, even inside the table. -/
example (bad : 2 ≤ b) : ¬ Extension a last f b out next i r :=
  fun ext => Nat.not_lt_of_ge bad ext.binary

/-- Old edges in an uninitialized new state would be observable. -/
example (dirty : arc a f 0 ≠ 0) : ¬ Extension a last f b out next i r :=
  fun ext => dirty (ext.spare (4*f+2) (by omega) (by omega))

end Complexity.Language.Examples.SuffixAutomaton
