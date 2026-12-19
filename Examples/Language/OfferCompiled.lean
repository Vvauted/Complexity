/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Offer
import Complexity.Computability.Ram.Compiler.Language.BufferAccess
import Complexity.Computability.Ram.Compiler.Language.FunctionContract
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget

/-!
# Compiling a conditional update and a dependent second call

Both clients run the same source. Input separation lets the second call
read the original array. Aliasing makes it read the new value instead.
The two calls share a stack slot and each contributes its own price.
-/

namespace Complexity.Language.Examples.Offer

open Ram.LanguageCompiler

/-- A leaf body needs no nested frames. -/
def lowerBudget := function_budget% Ops.program Ops.lowerId

/-- Both calls use the helper's certified bounds. -/
def relayBudget := function_budget% Ops.program Ops.relayId using [lowerBudget]

example : relayBudget.nesting.val = 1 := rfl

/-- The source execution already witnesses both reads on the appropriate
heaps. The launch supplies word ranges for the initial arguments and heap. -/
theorem relay_run {w heapLimit : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {h : Heap} {xs ys : Buffer .nat} {i j v : Nat}
    {a b : Array Nat}
    (launch : FunctionLaunch Ops.program Ops.relayId 1 heapLimit placement
      (Ops.relay_args xs ys i j v) h entry)
    (input : inputs a b xs ys i j v h) :
    ∃ outcome : FunctionExecution Ops.program Ops.relayId heapLimit placement
        (Ops.relay_args xs ys i j v) h entry,
      result a b xs ys i j v h outcome.value outcome.heap ∧
      outcome.result.steps ≤ relayBudget.steps := by
  exact relayBudget.execute launch (relay_total a b) input

/-- Disjoint views can share an object. Their input observations
suffice for both updates and the precise union of the two allowed writes. -/
theorem disjoint_execute {w heapLimit : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {h : Heap} {xs ys : Buffer .nat} {i j v : Nat}
    {a b : Array Nat}
    (launch : FunctionLaunch Ops.program Ops.relayId 1 heapLimit placement
      (Ops.relay_args xs ys i j v) h entry)
    (left : xs.Contents h a) (right : ys.Contents h b)
    (hi : i < a.size) (hj : j < b.size) (sep : xs.Disjoint ys) :
    ∃ outcome : FunctionExecution Ops.program Ops.relayId heapLimit placement
        (Ops.relay_args xs ys i j v) h entry,
      outcome.value = b[j] ∧
      xs.Contents outcome.heap (a.set i (min a[i] v) hi) ∧
      ys.Contents outcome.heap (b.set j (min b[j] a[i]) hj) ∧
      Heap.PreservesOutside ({(xs.object, xs.offset + i)} ∪ {(ys.object, ys.offset + j)})
        h outcome.heap ∧
      outcome.result.steps ≤ relayBudget.steps := by
  have ready : inputs a b xs ys i j v h :=
    ⟨left, hi, hj, fun _ _ ⟨_, _, update⟩ => update.contents_of_disjoint sep right⟩
  obtain ⟨outcome, ⟨_, _, ⟨_, rfl, first⟩, _, eq, last⟩, paid⟩ :=
    relay_run launch ready
  rw [eq] at last
  exact ⟨outcome, eq, last.contents_of_disjoint sep.symm first.contents, last.contents,
    first.frame.trans_union last.frame, paid⟩

/-- Pass the same cell twice. The second call sees the updated value
and leaves it there. Treating the two inputs as disjoint would incorrectly
predict that the caller always returns the initial element. -/
theorem alias_execute {w heapLimit : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {h : Heap} {xs : Buffer .nat} {i v : Nat} {a : Array Nat}
    (launch : FunctionLaunch Ops.program Ops.relayId 1 heapLimit placement
      (Ops.relay_args xs xs i i v) h entry)
    (left : xs.Contents h a) (hi : i < a.size) :
    ∃ outcome : FunctionExecution Ops.program Ops.relayId heapLimit placement
        (Ops.relay_args xs xs i i v) h entry,
      outcome.value = min a[i] v ∧
      xs.Contents outcome.heap (a.set i (min a[i] v) hi) ∧
      outcome.result.steps ≤ relayBudget.steps := by
  let b := a.set i (min a[i] v) hi
  have hj : i < b.size := by simpa [b] using hi
  have read : b[i] = min a[i] v := Array.getElem_set_self hi
  have ready : inputs a b xs xs i i v h := by
    refine ⟨left, hi, hj, ?_⟩
    rintro _ _ ⟨_, rfl, changed⟩
    exact changed.contents
  obtain ⟨outcome, ⟨_, _, ⟨_, rfl, _⟩, _, eq, last⟩, paid⟩ :=
    relay_run launch ready
  refine ⟨outcome, eq.trans read, ?_, paid⟩
  have same := last.contents
  rw [eq, Nat.min_eq_left (show b[i] ≤ a[i] by rw [read]; exact min_le_left _ _),
    Array.set_getElem_self] at same
  exact same

/-! ## Alternative with local feasibility proofs

For programs that compute new words the syntactic range check may fail.
The following separate route exhibits the read and write premises directly.
It proves feasibility for the accessed cells without a range condition on
all other cells. The two clients above do not need these lemmas.
-/

/-- The helper's body price. -/
def lowerPrice := lowerBudget.price

/-- The caller's body price. -/
def relayPrice := relayBudget.price

/-- A read at the given index and its conditional write are feasible. -/
theorem lower_realizable {w : Nat} (a : Array Nat) :
    FunctionRealizable Ops.program w 0 Ops.lowerId
      (fun args heap =>
        args.head.Contents heap a ∧ (∃ hi : args.tail.head < a.size, a[args.tail.head] < 2 ^ w) ∧
        args.head.length < 2 ^ w ∧ args.tail.tail.head < 2 ^ w) := by
  ram_source_realize (xs i v)
  all_goals
    rcases ‹xs.Contents _ a ∧ _› with ⟨obs, ⟨hi, fit⟩, len, val⟩
    have sz := obs.size_eq
    first | assumption | buffer_access | omega

/-- Reuse the same intermediate-heap premise as the source proof. -/
theorem relay_realizable {w : Nat} (a b : Array Nat) :
    FunctionRealizable Ops.program w 1 Ops.relayId
      (Ops.relay_onArgs (fun xs ys i j v h =>
        inputs a b xs ys i j v h ∧
        (∀ hi : i < a.size, a[i] < 2 ^ w) ∧ (∀ hj : j < b.size, b[j] < 2 ^ w) ∧
        xs.length < 2 ^ w ∧ ys.length < 2 ^ w ∧ v < 2 ^ w)) := by
  ram_source_realize (xs ys i j v)
  rename_i heap input
  rcases input with ⟨⟨left, hi, hj, next⟩, fa, fb, lenx, leny, fv⟩
  have sx := left.size_eq
  ram_source_call using (lower_realizable a), (lower_total a)
  all_goals first | exact ⟨left, ⟨hi, fa hi⟩, lenx, fv⟩ | exact ⟨left, hi⟩ | omega | skip
  rename_i old middle first small
  have now := next old middle first
  have sy := now.size_eq
  ram_source_call using (lower_realizable b), (lower_total b)
  all_goals first | exact ⟨now, ⟨hj, fb hj⟩, leny, small⟩ | exact ⟨now, hj⟩ | omega

/-- The same halted invocation has the two actual updates and pays for
both calls. The initial read fits by the entry representation. -/
theorem relay_execute {w heapLimit : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {h : Heap} {xs ys : Buffer .nat} {i j v : Nat}
    {a b : Array Nat}
    (launch : FunctionLaunch Ops.program Ops.relayId 1 heapLimit placement
      (Ops.relay_args xs ys i j v) h entry)
    (input : inputs a b xs ys i j v h)
    (second : ∀ hj : j < b.size, b[j] < 2 ^ w) :
    ∃ outcome : FunctionExecution Ops.program Ops.relayId heapLimit placement
        (Ops.relay_args xs ys i j v) h entry,
      result a b xs ys i j v h outcome.value outcome.heap ∧
      outcome.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl Ops.program)
        (lowerFunc Ops.program Ops.relayId) relayPrice.val + 1 := by
  refine launch.execute_le (relay_total a b) (relay_realizable a b)
    relayPrice.property input ?_
  intro current ranges
  change inputs a b xs ys i j v h at current
  have args : EnvFits (Γ := [.buffer .nat, .buffer .nat, .nat, .nat, .nat]) w
      (Ops.relay_args xs ys i j v) := @ranges
  exact ⟨current, fun hi => (launch.memory.read (current.1.read hi)).2.2,
    second,
    args .here, args (.there .here), args (.there (.there (.there (.there .here))))⟩

end Complexity.Language.Examples.Offer
