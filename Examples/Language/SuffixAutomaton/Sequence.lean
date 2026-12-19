/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Bridge
import Examples.Language.SuffixAutomaton.Execution
import Complexity.Computability.Ram.Compiler.Language.Session.Regions

/-! # Consecutive compiled extensions of a binary suffix automaton

A Series supplies the represented entries and their actual extension traces.
One arena and one capacity suffice. The footprint unions all accesses of
the same halted calls, including the preloaded prefix once.
-/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Ram.LanguageCompiler

variable {bits limit H cursor last f next i r n : Nat} {xs : Buffer .nat}
  {a out : Table} {cs w : List Bool} {c : Bool} {heap : Heap}
  {place : Nat → Ram.Word bits} {start : Ram.Source.State bits}

/-- Both growth bounds apply to every prefix that has a Series. -/
theorem Series.growth (s : Series a last f w cs out next i r) :
    f + cs.length ≤ next ∧ next ≤ f + 2*cs.length := by
  induction s with
  | nil => simp
  | cons _ step _ ih =>
    have := step.walk.next_id
    rw [List.length_cons]
    omega

/-- One measured invocation with its reusable returned arena. The safety
limit H can lie anywhere between the initial cursor and the stack base. -/
theorem runExtension (step : Extension a last f c.toNat out next i r)
    (obs : xs.Contents heap a) (width : 4*xs.length+4 < 2^bits)
    (cap : FunctionCapacity SAM.program SAM.extendId bits 0 limit)
    (sep : H ≤ limit) (mem : ArenaRep place cursor H heap start) :
    ∃ run : FunctionArenaExecution SAM.program SAM.extendId 0 limit place
        (SAM.extend_args xs last f c.toNat) heap start,
      run.value = next ∧ xs.Contents run.heap out ∧ run.cursor = cursor ∧
      run.result.steps ≤ price i r ∧ run.InRegions H := by
  have len := obs.size_eq
  have space := step.capacity
  have old := step.old
  have binary := step.binary
  have fits : EnvFits bits (SAM.extend_args xs last f c.toNat) := by
    intro τ v
    cases v with
    | here => exact (show xs.length < 2^bits by omega)
    | there v =>
      cases v with
      | here => exact (show last < 2^bits by omega)
      | there v =>
        cases v with
        | here => exact (show f < 2^bits by omega)
        | there v =>
          cases v with
          | here => exact (show c.toNat < 2^bits by omega)
          | there v => cases v
  have rooted : (SAM.extend_args xs last f c.toNat).Rooted heap := by
    intro τ v
    cases v with
    | here => exact obs.valid.rooted
    | there v => repeat' (cases v <;> first | exact True.intro | rename_i v)
  have body := (corePrice i r).property (limit := H) (cursor := cursor) step obs width
  obtain ⟨_, _, _, _, _, _, counted, same, paid⟩ := ArenaMeasured.exists_returned_iff.mp body
  obtain ⟨run, _, _, final, cost, regions⟩ :=
    counted.execute_regions cap sep fits rooted mem
  have result := run.post (extend_total step) ⟨obs, rfl, rfl, rfl⟩
  refine ⟨run, result.1, result.2, final.trans same, ?_, regions⟩
  rw [run.steps_eq, cost]
  exact Nat.add_le_add_right
    (Ram.LocalCompiler.Function.callSteps_mono _ _ (Nat.add_le_add_right paid 2)) 1

/-- A witnessed sequence. Every returned fresh ID and the complete target
state determine the next invocation. The last indices are actual steps
and the seeded union of physical accesses, respectively. -/
inductive Invocations (xs : Buffer .nat) (n limit H cursor : Nat) {bits : Nat} :
    (Nat → Ram.Word bits) → Heap → Ram.Source.State bits → Table → Nat → Nat → List Bool →
    (Nat → Ram.Word bits) → Heap → Ram.Source.State bits → Table → Nat →
    Nat → Nat → Nat → Finset (Ram.Word bits) → Prop where
  | nil {p e s a last f} :
      Invocations xs n limit H cursor p e s a last f [] p e s a f 0 0 0
        (Ram.initialSegment bits cursor)
  | cons {p e s a last f mid fresh i r cs q g z out next is rs steps touched} {c : Bool}
      (step : Extension a last f c.toNat mid fresh i r)
      (run : FunctionArenaExecution SAM.program SAM.extendId 0 limit p
        (SAM.extend_args xs last f c.toNat) e s)
      (ret : run.value = fresh) (table : xs.Contents run.heap mid)
      (store : Storage mid fresh n) (same : run.cursor = cursor)
      (paid : run.result.steps ≤ price i r) (regions : run.InRegions H)
      (tail : Invocations xs n limit H cursor run.finalPlacement run.heap run.nextEntry
        mid f fresh cs q g z out next is rs steps touched) :
      Invocations xs n limit H cursor p e s a last f (c :: cs) q g z out next
        (i+is) (r+rs) (run.result.steps + steps) (run.heapAccesses ∪ touched)

/-- A shared physical cover bounds all calls together, even with a gap
between the preloaded objects and the entry frame. -/
theorem Invocations.cover {q g z steps touched}
    (runs : Invocations xs n limit H cursor place heap start a last f cs q g z out next
      i r steps touched) (reserved : cursor ≤ H) :
    touched ⊆ Ram.addressInterval bits 0 H ∪
      Ram.addressInterval bits limit (Ram.ABI.frameSize (programControl SAM.program)) := by
  induction runs with
  | nil =>
    intro address member
    obtain ⟨index, before, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨index,
      Finset.mem_range.mpr ((Finset.mem_range.mp before).trans_le reserved), by simp⟩)
  | cons _ _ _ _ _ _ _ regions _ ih =>
    exact Finset.union_subset (by simpa only [Nat.zero_add, Nat.one_mul] using regions.accesses) ih

/-- Substitute the actual installation and redirect counts only after
constructing the whole chain. No launch is supplied at intermediate states. -/
theorem Series.run (s : Series a last f w cs out next i r)
    (store : Storage a f n) (obs : xs.Contents heap a) (width : 32*n+36 < 2^bits)
    (cap : FunctionCapacity SAM.program SAM.extendId bits 0 limit)
    (sep : H ≤ limit) (mem : ArenaRep place cursor H heap start) :
    ∃ q g z steps touched,
      Invocations xs n limit H cursor place heap start a last f cs q g z out next i r steps touched ∧
      xs.Contents g out ∧ Storage out next n ∧ ArenaRep q cursor H g z ∧
      steps ≤ price 0 0 * cs.length + perChange * (i+r) := by
  induction s generalizing heap place start with
  | nil => exact ⟨place, heap, start, 0, _, .nil, obs, store, mem, Nat.zero_le _⟩
  | cons _ step _ ih =>
    have fit := store.width width
    rw [obs.size_eq] at fit
    obtain ⟨run, ret, table, same, paid, regions⟩ := runExtension step obs fit cap sep mem
    have after := store.after step
    have memory := regions.arena
    rw [same] at memory
    obtain ⟨q, g, z, steps, touched, calls, contents, saved, final, bound⟩ := ih after table memory
    refine ⟨q, g, z, run.result.steps + steps, run.heapAccesses ∪ touched,
      .cons step run ret table after same paid regions calls, contents, saved, final, ?_⟩
    rw [price_affine] at paid
    simp only [List.length_cons, Nat.mul_succ, Nat.mul_add] at bound paid ⊢
    omega

/-- Preloaded zero rows, including the null row and the root. -/
def zeroTable (n : Nat) : Table := Array.replicate (4*(2*n+2)) 0

/-- The first bit requires no assumption of a represented history. -/
theorem firstExtension (room : 0 < n) (c : Bool) :
    ∃ mid fresh i r, Extension (zeroTable n) 1 2 c.toNat mid fresh i r ∧
      Storage mid fresh n ∧ (fresh = 3 ∨ fresh = 4) := by
  obtain ⟨store, rep⟩ := initial n
  obtain ⟨mid, fresh, i, r, step, _⟩ := rep.extend store (by simp) room c
  exact ⟨mid, fresh, i, r, step, store.after step, step.walk.next_id⟩

/-- The explicit Series premise is independent of its derived linear cost.
The final unused rows remain zero even if a call did not clone. -/
theorem Series.runLinear (s : Series (zeroTable n) 1 2 [] cs out next i r)
    (obs : xs.Contents heap (zeroTable n)) (width : 32*n+36 < 2^bits)
    (cap : FunctionCapacity SAM.program SAM.extendId bits 0 limit)
    (sep : H ≤ limit) (mem : ArenaRep place cursor H heap start) :
    ∃ q g z steps touched,
      Invocations xs n limit H cursor place heap start (zeroTable n) 1 2 cs
        q g z out next i r steps touched ∧
      xs.Contents g out ∧ Storage out next n ∧ ArenaRep q cursor H g z ∧
      2 + cs.length ≤ next ∧ next ≤ 2 + 2*cs.length ∧
      steps ≤ (price 0 0 + perChange * 3) * cs.length ∧
      touched.card ≤ H + Ram.ABI.frameSize (programControl SAM.program) := by
  obtain ⟨q, g, z, steps, touched, runs, table, saved, final, paid⟩ :=
    s.run (initial n).1 obs width cap sep mem
  refine ⟨q, g, z, steps, touched, runs, table, saved, final, s.growth.1, s.growth.2, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc perChange]
    exact paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left perChange s.linear) _)
  · exact (Finset.card_le_card (runs.cover mem.cursor_le)).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Ram.addressInterval_card_le _ _ _) (Ram.addressInterval_card_le _ _ _)))

/-- Without enough room for both new rows even the first bit cannot run. -/
example {q g z steps touched} :
    ¬ Invocations xs 0 limit H cursor place heap start (zeroTable 0) 1 2 (c :: cs)
      q g z out next i r steps touched := by
  intro runs
  cases runs with
  | cons step _ _ _ _ _ _ _ _ =>
    exact no_short_table (by simp [zeroTable]) step

end Complexity.Language.Examples.SuffixAutomaton.Bridge
