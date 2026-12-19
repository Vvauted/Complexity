/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation
import Complexity.Computability.Ram.Compiler.Language.Session.Regions

/-!
# Physical address bounds across repeated loads and calls

A RAM loop reads an input stream of nonzero tokens terminated by zero.
It loads the same heap word on every pass. The last pass also loads it.
The stream is external to the heap. The second example uses the seeded
address sets from arena initialization and callbacks.
-/

namespace Examples.Language.Footprint

open Ram

/-- Load through register zero before each stream read, including the sentinel. -/
def code : Code := [.load 1 0, .read 1, .branchZero 1 4, .jump 0, .halt]

variable {w : Nat} {token : Word w}

private theorem terminates (nonzero : token ≠ 0) (count : Nat) (s : State w)
    (pc : s.pc = 0) (running : s.status = .running)
    (stream : s.input = List.replicate count token ++ [0]) :
    ∃ t, runExact code (4 * count + 4) s = some t ∧ t.status = .halted := by
  induction count generalizing s with
  | zero =>
    simp [runExact, step, code, pc, running, execInstr, stream, State.setReg, State.next]
  | succ count ih =>
    rw [Nat.mul_succ]
    generalize 4 * count + 4 = remaining at ih ⊢
    have more : token ≠ 0#w := nonzero
    simp [runExact, step, code, pc, running, execInstr, stream, List.replicate_succ,
      State.setReg, State.next, more]
    apply ih <;> rfl

private theorem only_zero {s t : State w} {n : Nat}
    (run : Exec code n s t) (initial : s.regs 0 = 0) :
    heapAccesses code n s ⊆ {0} := by
  apply run.heapAccesses_subset_of_invariant (fun state => state.regs 0 = 0) initial
  intro current next fixed transition
  obtain ⟨running, instr, fetch, rfl⟩ := step_iff.mp transition
  rw [stepHeapAccesses_of_fetch running fetch]
  have member := List.mem_of_getElem? fetch
  simp [code] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simp [execInstr, Instr.heapAccesses, fixed]
  · simp only [execInstr]
    split <;> simp [Instr.heapAccesses, fixed]
  · simp only [execInstr]
    split <;> simp [Instr.heapAccesses, fixed]
  · simp [execInstr, Instr.heapAccesses, fixed]
  · simp [execInstr, Instr.heapAccesses, fixed]

/-- Unboundedly many passes at one fixed machine width. Each complete run
has exactly one accessed word and halts after four transitions per pass. -/
theorem repeated_load (nonzero : token ≠ 0) (count : Nat) :
    let start := State.initial (List.replicate count token ++ [0])
    let steps := 4 * count + 4
    ∃ finish, SpaceBound code steps start finish ∅ 1 ∧
      spaceWords code steps start ∅ = 1 := by
  intro start steps
  obtain ⟨finish, actual, halted⟩ := terminates nonzero count start rfl rfl rfl
  have run : Exec code steps start finish := runExact_iff.mp actual
  have accesses := only_zero run rfl
  have bound : spaceWords code steps start ∅ ≤ 1 := by
    ram_footprint [accesses] within ({0} : Finset (Word w))
  have first : heapAccesses code 1 start = {0} := by
    rw [heapAccesses_one, stepHeapAccesses_of_fetch (instr := .load 1 0) rfl rfl]
    rfl
  have lower : 1 ≤ spaceWords code steps start ∅ := by
    have le : 1 ≤ steps := by unfold steps; omega
    have small : spaceWords code 1 start ∅ = 1 := by simp [spaceWords, spaceFootprint, first]
    exact small.symm.le.trans (spaceWords_time_mono le)
  exact ⟨finish, ⟨run, halted, bound⟩, Nat.le_antisymm bound lower⟩

/-- The load preserves all memory while contributing one address. -/
example {s t : State w} (pc : s.pc = 0) (run : Exec code 1 s t) :
    t.mem = s.mem ∧ spaceWords code 1 s ∅ = 1 := by
  have running := running_of_step (Exec.one_iff.mp run)
  have fetch : code[s.pc]? = some (.load 1 0) := by rw [pc]; rfl
  have writes : heapWrites code 1 s ⊆ ∅ := by
    rw [heapWrites_one, stepHeapWrites_of_fetch running fetch]
    exact Finset.Subset.refl _
  fail_if_success
    have : heapAccesses code 1 s ⊆ ∅ := by ram_footprint [writes]
  constructor
  · funext address
    exact run.mem_eq_of_writes_subset writes (Finset.notMem_empty address)
  · simp [spaceWords, spaceFootprint, heapAccesses_one,
      stepHeapAccesses_of_fetch running fetch, Instr.heapAccesses]

/-- A cap on all actual accesses need not cover the fixed input reservation. -/
example {c : Code} {s : State w} {n cursor limit : Nat}
    (below : ∀ a ∈ heapAccesses c n s, a.toNat < limit) :
    spaceWords c n s (initialSegment w cursor) ≤ max cursor limit := by
  have accesses := subset_initialSegment_of_lt below
  fail_if_success
    have : spaceWords c n s (initialSegment w cursor) ≤ limit := by
      ram_footprint [accesses] within initialSegment w limit
  ram_footprint [accesses] within initialSegment w (max cursor limit)

open Ram.LanguageCompiler Complexity.Language

/-- The initializer and all later calls share the actual stack base.
The callback inclusion already carries the initializer's full footprint. -/
example {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {depth base H cursor frames : Nat}
    {placement : Nat → Word w} {args : Env signatures[fn].params}
    {heap : Heap} {entry : Source.State w} {footprint : Finset (Word w)}
    (initial : FunctionArenaExecution program fn depth base placement args heap entry)
    (regions : initial.InRegions H)
    (callbacks : footprint ⊆ (initialSegment w cursor ∪ initial.heapAccesses) ∪
      (addressInterval w 0 H ∪ addressInterval w base frames))
    (reserved : cursor ≤ H) :
    footprint.card ≤ H + max ((depth + 1) * ABI.frameSize (programControl program)) frames := by
  fail_if_success
    ram_footprint [callbacks, regions.accesses] within
      addressInterval w 0 H ∪ addressInterval w base frames
  ram_footprint [callbacks, regions.accesses] within
    addressInterval w 0 H ∪ addressInterval w base
      (max ((depth + 1) * ABI.frameSize (programControl program)) frames)

end Examples.Language.Footprint
