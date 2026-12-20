/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Space
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget

/-!
# Passing a return value to the next invocation

[Verification](ComplexityDocs/Verification.html) ·
[Function budgets](ComplexityDocs/Verification/FunctionBudget.html)

A host repeatedly calls one preloaded function. Each call flips a bit.
The host uses the returned bit as the next argument and resumes with the
halted machine's data state. Placement and the heap limit stay fixed.
The instruction counts cover the invocations, excluding host scheduling
and input loading.

Import `Complexity.Computability.Ram.Compiler.Language.CallSeries` for
the history and `Complexity.Computability.Ram.Compiler.Language.FunctionBudget`
for the single-call proof. For physical addresses, import
`Complexity.Computability.Ram.Compiler.Language.CallSeries.Space`, which
also brings in the history API.

Start with a source contract independent of the machine and any budget.
-/

namespace ComplexityDocs.Verification.CallSeries

open Complexity.Language Ram.LanguageCompiler

source_program Switch where
  def flip (bit : Bool) : Bool := do
    if bit then
      return false
    else
      return true

private theorem flip_total :
    Switch.flip_contract (fun _ _ => True)
      (fun bit h value finish => value = (!bit) ∧ finish = h) := by
  apply (Switch.flip_total_iff _ _).mpr
  intro bit h _
  refine ⟨!bit, h, ?_, rfl, rfl⟩
  cases bit <;> rw [Switch.flip_eq] <;> rfl

/-!
## Describe one transition

Use `args` to select the input from the current model. Either bit is
valid on every source heap. In `post`, tie the next model to the actual
return and bound the instructions of that very call. The compiler
derives the bound from the function body.

Use `Advances` and `budget.execute` when the model, heap and instruction
count in `post` suffice. To bound touched words later, use `AdvancesWith`
and `budget.execute_within`. The extra conjunct keeps `call.Within 0` on
the very call whose value becomes the next bit.

Build the launch from the shared capacity and the current memory proof.
The positive word width makes both bit values fit.
-/

private def budget := function_budget% Switch.program Switch.flipId

private def flips : CallSeries Switch.program Switch.flipId Bool where
  args _ bit := Switch.flip_args bit
  valid _ _ := True
  post _ bit h value next finish steps :=
    next = value ∧ value = (!bit) ∧ finish = h ∧ steps ≤ budget.steps

variable {w limit count : Nat} {placement : Nat → Ram.Word w}
  {bit : Bool} {heap : Heap} {entry : Ram.Source.State w}

private theorem advancesWithin (capacity : FunctionCapacity Switch.program Switch.flipId w 0 limit) :
    flips.AdvancesWith limit placement count (fun _ _ _ _ call => call.Within 0) := by
  intro _ _ current h e _ memory
  have one : 1 < 2 ^ w := Nat.one_lt_two_pow capacity.positive.ne'
  have launch : FunctionLaunch Switch.program Switch.flipId 0 limit placement
      (Switch.flip_args current) h e := by
    refine ⟨capacity, ?_, memory⟩
    exact (EnvFits.cons_bool_iff current Env.empty).mpr ⟨by split <;> omega, EnvFits.empty w⟩
  obtain ⟨call, ⟨value, same⟩, paid, kept⟩ := budget.execute_within launch flip_total trivial
  exact ⟨call, call.value, trivial, ⟨rfl, value, same, paid⟩, kept⟩

/-!
To reuse this transition with the ordinary history constructor, drop
the last conjunct. The launch and the proof of `post` stay shared.
-/

private theorem advances (capacity : FunctionCapacity Switch.program Switch.flipId w 0 limit) :
    flips.Advances limit placement count := by
  intro i hi current h e valid memory
  obtain ⟨call, next, preserved, post, _⟩ := advancesWithin capacity i hi current h e valid memory
  exact ⟨call, next, preserved, post⟩

/-!
## Build a history

`exists_history` takes the initial invariant, the initial memory proof
and the transition. It supplies each later memory proof. With zero calls
the transition is vacuous, so even the capacity premise can be dropped.
States are specified through `count`. Calls and charges are specified
only at indices strictly below `count`.
-/

private theorem history (count : Nat) (bit : Bool)
    (capacity : FunctionCapacity Switch.program Switch.flipId w 0 limit)
    (memory : HeapRep placement limit heap entry) :
    Nonempty (flips.History limit placement count bit heap entry) :=
  flips.exists_history trivial memory (advances capacity)

example (memory : HeapRep placement limit heap entry) :
    Nonempty (flips.History limit placement 0 bit heap entry) :=
  flips.exists_history trivial memory fun i hi => (Nat.not_lt_zero i hi).elim

/-!
For example, an empty heap needs no reserved words. On this 16-bit
machine the code and one stack frame fit for any number of successive
calls. The depth bound of zero counts nested calls only.
-/

example : Nonempty (flips.History 0 (fun _ => (0 : Ram.Word 16)) count bit
    ⟨#[]⟩ (.initial [])) := by
  refine history count bit ?_ (HeapRep.empty ..)
  exact ⟨by decide, by decide, by decide⟩

/-!
For one call, read the returned words from the recorded target. The
source value in `post` is the same value encoded by `returned`.
-/

example (launch : FunctionLaunch Switch.program Switch.flipId 0 limit placement
    (Switch.flip_args bit) heap entry) :
    ∃ s : flips.History limit placement 1 bit heap entry,
      Ram.LocalCompiler.Function.returnedValues 1 (s.targets 0) =
        valueWords placement (τ := .bool) (!bit) ∧ s.steps 0 ≤ budget.steps := by
  obtain ⟨s⟩ := history 1 bit launch.toFunctionCapacity launch.memory
  obtain ⟨_, value, _, paid⟩ := s.post 0 (by decide)
  refine ⟨s, (s.returned 0 (by decide)).trans ?_, paid⟩
  rw [value, s.initial_model]

/-!
Two flips restore the original bit. The two charges add even though
the source heap never changes.
-/

example (capacity : FunctionCapacity Switch.program Switch.flipId w 0 limit)
    (memory : HeapRep placement limit heap entry) :
    ∃ s : flips.History limit placement 2 bit heap entry,
      s.models 2 = bit ∧ s.heaps 2 = heap ∧ s.steps 0 + s.steps 1 ≤ 2 * budget.steps := by
  obtain ⟨s⟩ := history 2 bit capacity memory
  obtain ⟨first, value₀, same₀, paid₀⟩ := s.post 0 (by decide)
  obtain ⟨second, value₁, same₁, paid₁⟩ := s.post 1 (by decide)
  refine ⟨s, ?_, same₁.trans (same₀.trans s.initial_heap), ?_⟩
  · rw [second, value₁, first, value₀, s.initial_model, Bool.not_not]
  · rw [two_mul]
    exact Nat.add_le_add paid₀ paid₁

/-!
## Count distinct words across calls

`FunctionCapacity` says the code and the proposed stack allowance fit
the word width. It cannot establish how deep a particular invocation
went. Use `exists_history_with` to retain the proof that each actual
invocation stayed within its allowance. Here `kept i hi` certifies
`s.call i hi`, the same call whose instruction bound appears in `s.post`.

Every flip uses at most one stack frame because it makes no nested calls.
The union counts a reused word once, so the bound stays fixed as the
number of flips grows. Every prefix, including the empty one, touches
a subset of those words.
-/

example (capacity : FunctionCapacity Switch.program Switch.flipId w 0 limit)
    (memory : HeapRep placement limit heap entry) :
    ∃ s : flips.History limit placement count bit heap entry,
      (∀ i, i < count → s.steps i ≤ budget.steps) ∧
      s.heapAccesses.card ≤ limit + Ram.ABI.frameSize (programControl Switch.program) ∧
      ∀ n (le : n ≤ count), (s.take le).heapAccesses ⊆ s.heapAccesses := by
  obtain ⟨s, kept⟩ := flips.exists_history_with (initial := bit) (count := count)
    trivial memory (advancesWithin capacity)
  refine ⟨s, fun i hi => (s.post i hi).2.2.2, ?_, fun _ le => s.heapAccesses_take_subset le⟩
  simpa only [Nat.one_mul] using s.heapAccesses_card_le kept

/-!
## Inspect the handoff

Use `take` to inspect the first two calls of a longer history without
launching either one again. The second call receives the first return
in both equations. The source starts with the intermediate heap and
the runner starts with the data state of the first halted target.
-/

example (calls : flips.History limit placement count bit heap entry) (two : 2 ≤ count) :
    let s := calls.take two
    Switch.program.eval Switch.flipId (Switch.flip_args (s.call 0 (by decide)).value)
        (s.heaps 1) = Part.some (.ok (s.models 2), s.heaps 2) ∧
    Ram.LocalCompiler.Function.runUntil (programControl Switch.program)
        (lowerProgram Switch.program) Switch.flipId.val 1 limit
        (envWords placement (Switch.flip_args (s.call 0 (by decide)).value))
        (Ram.Source.State.ofRam (s.targets 0)) =
      some ⟨s.targets 1, s.steps 1, .halted⟩ := by
  intro s
  have first := (s.post 0 (by decide)).1
  have source := s.source 1 (by decide)
  have run := s.run 1 (by decide)
  rw [← (s.post 1 (by decide)).1, first] at source
  rw [first, s.resumed 0 (by decide)] at run
  exact ⟨source, run⟩

/-!
## Check the boundaries

Even a leaf call cannot have a zero instruction count. Use the recorded
execution's step equation, which includes the final halt.
-/

example (s : flips.History limit placement count bit heap entry) (i : Nat) (hi : i < count) :
    0 < s.steps i :=
  s.steps_pos i hi

/-!
An empty source heap leaves every RAM word unconstrained by `HeapRep`.
Changing one word still represents that heap, but violates `resumed`.
-/

example (s : flips.History limit placement 2 bit ⟨#[]⟩ entry)
    (a v : Ram.Word w) (different : v ≠ (s.entries 1).mem a) :
    let changed := (s.entries 1).setMem a v
    HeapRep placement limit (s.heaps 1) changed ∧
      changed ≠ Ram.Source.State.ofRam (s.targets 0) := by
  constructor
  · rw [(s.post 0 (by decide)).2.2.1, s.initial_heap]
    exact HeapRep.empty ..
  · rw [← s.resumed 0 (by decide)]
    intro same
    apply different
    simpa using congrArg (fun e : Ram.Source.State w => e.mem a) same

end ComplexityDocs.Verification.CallSeries
