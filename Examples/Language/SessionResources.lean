/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Session.TimeSpace
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Buffer.PrepareReuseSpace
import Complexity.Computability.Ram.Compiler.Language.Program.Input
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Std.Tactic.Do

/-!
# Repeated lookups in one retained array

The initializer receives only the table. A callback reads one current index
and returns the same view for the next call. Every admissible history has the
requested replies in order, linear total time in the number of requests, and
physical space linear in the table size independently of the history length.
Both envelopes include initialization, including for the empty table.
-/

namespace Complexity.Language.Examples.SessionResources

open Ram.LanguageCompiler
open scoped Part.TotalCorrectness

source_program Table where
  def start (table : Buffer Nat) : Buffer Nat := do
    return table

  def lookup (table : Buffer Nat) (index : Nat) : Nat × Buffer Nat := do
    let value ← table.get index
    return (value, table)

/-- The two compiled entry points share one private buffer descriptor. -/
def service : Session [.buffer .nat] [.nat] .nat where
  signatures := Table.signatures
  program := Table.program
  stateTy := .buffer .nat
  init := Table.startId
  step := Table.lookupId
  init_signature := rfl
  step_signature := rfl

/-- The only external port of a lookup is its index. -/
def request (index : Nat) : Env [.nat] := Env.cons index Env.empty

/-- The source contract has no width, capacity or cost premise. -/
theorem lookup_total (xs : Array Nat) :
    Table.lookup_contract
      (fun table index heap => table.Contents heap xs ∧ index < xs.size)
      (fun table index heap result finish => result = (xs[index]!, table) ∧ finish = heap) := by
  apply (Table.lookup_contract_iff_triple _ _).mpr
  intro table index heap
  rw [Table.lookup_eq]
  mvcgen
  rename_i current entry
  obtain ⟨rfl, observed, bound⟩ := entry
  refine ⟨xs, bound, observed, ?_⟩
  mvcgen
  all_goals simp [getElem!_pos xs index bound]

private theorem start_total :
    Table.start_contract (fun _ _ => True)
      (fun table heap result finish => result = table ∧ finish = heap) := by
  apply (Table.start_total_iff _ _).mpr
  intro table heap _
  rw [Table.start_eq]
  exact ⟨table, heap, rfl, rfl, rfl⟩

private theorem start_realizable {w : Nat} :
    FunctionRealizable Table.program w 0 Table.startId
      (fun args _ => args.head.length < 2 ^ w) := by
  ram_source_realize (table)

private theorem lookup_realizable {xs : Array Nat} {w : Nat}
    (base : 1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth xs ≤ w) :
    FunctionRealizable Table.program w 0 Table.lookupId
      (fun args heap => args.head.Contents heap xs ∧ args.tail.head < xs.size) := by
  ram_source_realize (table index)
  all_goals
    obtain ⟨observed, bound⟩ := ‹table.Contents _ xs ∧ index < xs.size›
    have size := observed.size_eq
    have fits := Ram.LanguageCompiler.ArrayFunction.size_lt_word base
    first
    | exact ⟨xs[index], observed.read bound, Ram.LanguageCompiler.ArrayFunction.cell_lt_word
        base index bound⟩
    | omega

private def startCost : { n : Nat // FunctionCostBound Table.program Table.startId
    (fun _ _ => True) (fun _ _ => n + 2) } := ⟨_, by
  ram_source_cost_intro (table)
  intro heap _
  ram_source_cost_step⟩

private def lookupCost : { n : Nat // FunctionCostBound Table.program Table.lookupId
    (fun _ _ => True) (fun _ _ => n + 2) } := ⟨_, by
  ram_source_cost_intro (table index)
  intro heap _
  ram_source_cost_step⟩

/-- Any sequence of in-bounds indices, including repeated indices. Only the
array and the declared time target determine the width scale. -/
theorem resources :
    service.TraceTimeSpaceOOn (α := Array Nat) (ω := fun _ => List Nat) request
      (fun xs queries => ∀ i ∈ queries, i < xs.size)
      (fun xs queries inputs replies => inputs = queries ∧
        List.Forall₂ (fun i reply => reply.1 = xs[i]!) queries replies)
      (fun _ queries => queries.length) (fun xs _ => xs.size) := by
  let startTime := Ram.LocalCompiler.Function.callSteps (programControl Table.program)
    (lowerFunc Table.program Table.startId) (startCost.val + 2) + 1
  let lookupTime := Ram.LocalCompiler.Function.callSteps (programControl Table.program)
    (lowerFunc Table.program Table.lookupId) (lookupCost.val + 2) + 1
  let frame := Ram.ABI.frameSize (programControl Table.program)
  refine ⟨service.capacityOverhead 0 0, startTime + lookupTime, 1 + frame, ?_⟩
  intro xs queries legal w admitted
  have base : 1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth xs ≤ w :=
    Complexity.Program.timeWidth_base admitted
  obtain ⟨startCapacity, lookupCapacity⟩ := service.capacity_of_le 0 0
    (words := xs) le_rfl ((Complexity.Program.width_le_timeWidth _ xs _).trans admitted)
  let current := Ram.LanguageCompiler.Session.State.ofInput xs w base
  have size := Ram.LanguageCompiler.ArrayFunction.size_lt_word base
  have separated := current.arena.cursor_le
  have small := current.arena.restrict_limit le_rfl separated (by
    intro id _ _ _
    change (BitVec.ofNat w 1).toNat ≤ current.cursor
    rw [Ram.Word.ofNat_toNat_of_lt (Nat.one_lt_two_pow startCapacity.positive.ne')]
    exact current.arena.cursor_pos)
  obtain ⟨init, _, regions, setup⟩ := start_realizable.execute_regions
    (args := service.initArgs (ArrayFunction.inputArgs xs)) startCost.property size trivial
    startCapacity separated (Ram.LanguageCompiler.ArrayFunction.inputArgs_fits base)
    (Ram.LanguageCompiler.ArrayFunction.inputArgs_rooted xs) small
  obtain ⟨returned, unchanged⟩ := init.post start_total trivial
  have initial : (ArrayFunction.inputBuffer xs).Contents init.heap xs :=
    unchanged.symm ▸ ArrayFunction.inputBuffer_contents xs
  have inputFits (i : Nat) (valid : i < xs.size) : EnvFits w (request i) :=
    EnvFits.cons (τ := .nat) (EnvFits.empty _) i (valid.trans size)
  obtain ⟨replies, finish, memory, steps, footprint, run, answers, _, _, time, space⟩ :=
    Ram.LanguageCompiler.Session.SpaceRuns.exists_le_of_step
      (session := service) (current := current) (args := ArrayFunction.inputArgs xs)
      (state := ArrayFunction.inputBuffer xs) (depth := 0)
      request (fun table world => Buffer.Contents table world.heap xs)
      (fun i => i < xs.size) (fun _ => lookupTime)
      (fun i reply => reply.1 = xs[i]!) (by
        intro table world i observed arena valid
        have length : (table : Buffer .nat).length < 2 ^ w := observed.size_eq ▸ size
        have fits : EnvFits w (service.stepArgs table (request i)) :=
          EnvFits.cons (τ := .buffer .nat) (inputFits i valid) table length
        have rooted : (service.stepArgs table (request i)).Rooted world.heap :=
          Env.Rooted.cons (τ := .buffer .nat)
            (Env.Rooted.cons (τ := .nat) (Env.Rooted.empty world.heap) i trivial)
            table observed.valid.rooted
        obtain ⟨outcome, _, next, cost⟩ := (lookup_realizable base).execute_regions
          (args := service.stepArgs table (request i)) lookupCost.property
          ⟨observed, valid⟩ trivial lookupCapacity separated fits rooted arena
        obtain ⟨answer, same⟩ := outcome.post (lookup_total xs) ⟨observed, valid⟩
        refine ⟨xs[i]!, table, outcome, answer, rfl, ?_, next, cost⟩
        change Buffer.Contents table outcome.heap xs
        rw [same]
        exact observed)
      init returned initial regions le_rfl queries legal
  refine ⟨queries, replies, finish, memory, steps, footprint,
    fun i hi => inputFits i (legal i hi), run, ⟨rfl, answers⟩, ?_, ?_⟩
  · have bound : steps ≤ startTime + queries.length * lookupTime := by
      apply time.trans
      exact Nat.add_le_add setup (by simp [List.map_const', List.sum_replicate, smul_eq_mul])
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm lookupTime queries.length]
    omega
  · change footprint.card ≤ xs.size + 1 + max (1 * frame) (1 * frame) at space
    simp only [max_self, Nat.one_mul] at space
    change footprint.card ≤ (1 + frame) * (1 + xs.size)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- For sessions whose requests are themselves loaded arrays, a total step
budget also gives a coarse physical bound. The loader may grow its cache
and later overwrite it. No assumption on the callback's algorithm is needed. -/
theorem prepared_space {w limit budget : Nat} {configuration : List Ty} {response : Ty}
    {session : Session configuration [.buffer .nat] response}
    {args : Env configuration} {current finalMemory : Ram.LanguageCompiler.Session.State w limit}
    {inputs : List (Array Nat)} {replies : List (Value response × Heap)}
    {finalCache : Buffer.PrepareReuse.Cache} {finish : Value session.stateTy}
    {steps : Nat} {seed footprint : Finset (Ram.Word w)}
    (run : Ram.LanguageCompiler.Session.StatefulPreparedSpaceRuns session
      Ram.LanguageCompiler.Buffer.PrepareReuse.prepareSpace none args current inputs replies
      finalCache finish finalMemory steps seed footprint)
    (time : steps ≤ budget) :
    footprint.card ≤ seed.card + budget :=
  (run.card_le (fun _ _ _ _ _ _ _ _ _ loaded =>
    Ram.LanguageCompiler.Buffer.PrepareReuse.SpaceRun.card_le loaded)).trans
      (Nat.add_le_add_left time _)

end Complexity.Language.Examples.SessionResources
