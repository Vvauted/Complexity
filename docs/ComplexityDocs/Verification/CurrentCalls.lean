/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import ComplexityDocs.Verification.IntermediateCalls

/-!
# Pass the updated cell to the next call

Use the program in [Updating a cell between calls](ComplexityDocs/Verification/IntermediateCalls.html).
The caller knows the initial array and a valid index. The two successful
stores are now conclusions of the proof. The second payload is the
returned index plus one, independent of the initial payload.
-/

namespace ComplexityDocs.Verification.CurrentCalls

open Complexity.Language Ram.LanguageCompiler
open ComplexityDocs.Verification.IntermediateCalls

variable (a : Array Nat)

/-!
## Prove both effects

The first contract keeps the returned index, successful store and new
snapshot together. The second asks for the payload at its own entry
heap. Its offset makes the expected value explicit.
-/

private def ready (xs : Buffer .nat) (i _v : Nat) (h : Heap) : Prop :=
  xs.Contents h a ∧ i < a.size

private theorem putTotal : Entries.put_contract (ready a)
    (fun xs i v h j f => j = i ∧ h.write xs i v = .ok f ∧
      xs.Contents f (a.setIfInBounds i v)) := by
  apply FunctionTotal.of_wp
  rintro args h ⟨seen, bound⟩
  source_path +access
  refine ⟨rfl, by assumption, ?_⟩
  rw [Array.setIfInBounds_def, dif_pos bound]
  assumption

private theorem fetchTotal (offset : Nat) : Entries.fetch_contract
    (fun xs i h => h.read xs i = .ok (i + offset))
    (fun _ i h n f => n = i + offset ∧ f = h) := by
  apply FunctionTotal.of_wp
  intro args h read
  source_path
  exact ⟨rfl, rfl⟩

/-- The two writes share the heap returned by the first call. The
reader leaves the second heap unchanged. -/
private theorem checkTotal : Entries.checkCell_contract (ready a)
    (fun xs i v h n f => n = i + 1 ∧
      ∃ mid, h.write xs i v = .ok mid ∧ mid.write xs i (i + 1) = .ok f) := by
  apply FunctionTotal.of_wp
  rintro args h ⟨seen, bound⟩
  source_path +access calls [putTotal a, fetchTotal 1]
  refine ⟨rfl, ?_⟩
  exact ⟨_, by assumption, by assumption⟩

/-!
## Reuse the contracts for work and depth

Give the driver a resource certificate and a total contract for each
call in program order. It uses the first result for the assignment,
constructs the intervening store on that call's output heap and
justifies the read required by the second call. Initialization adds
two to the body work of 165. Sequential calls share one level.
-/

private def writer := function_budget% Entries.program Entries.putId
private def reader := function_budget% Entries.program Entries.fetchId

private def budget := function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready a))
  using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]

example : (budget a).work = 167 := rfl
example : (budget a).depth = 1 := rfl

private theorem paired : FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready a)) (fun _ _ => 167) (fun _ _ => 1) := by
  ram_source_calls_intro
  ram_source_calls using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]
  all_goals exact Nat.le_refl _

/-!
## Add a symbolic charge to the writer

Allow the writer an extra `k` instructions. The caller invokes it once,
so the same `k` suffices on top of the original work, including entry
initialization. The reader and the nesting bound stay unchanged.
-/

private theorem charge (k : Nat) : FunctionWorkDepth Entries.program Entries.putId
    (fun _ _ => True) (fun _ _ => writer.price.val + k) (fun _ _ => writer.nesting.val) :=
  writer.property.mono_bound (fun _ _ _ => Nat.le_add_right _ _) (fun _ _ _ => Nat.le_refl _)

private theorem chargedCaller (k : Nat) : FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready a)) (fun _ _ => (budget a).work + k) (fun _ _ => 1) := by
  ram_source_calls_intro
  ram_source_calls using [(charge k, putTotal a), (reader.property, fetchTotal 1)]
  all_goals ram_bound [budget]

-- The same allowance cannot cover a writer certificate charging one more.
variable (k : Nat) in
#guard_msgs (drop info) in
#check_failure (show FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready a)) (fun _ _ => (budget a).work + k) (fun _ _ => 1) from by
  ram_source_calls_intro
  ram_source_calls using [(charge (k + 1), putTotal a), (reader.property, fetchTotal 1)]
  all_goals ram_bound [budget])

/-!
## What the caller still needs

An unchanged handle tells us neither the returned index nor the contents
at the returned heap. Drop one fact at a time, keeping valid helper
theorems. The input snapshot may supply a size, but it cannot supply
the contents after the call.
-/

private theorem noSnapshot : Entries.put_contract (ready a)
    (fun xs i v h j f => j = i ∧ h.write xs i v = .ok f) :=
  FunctionTotal.consequence (putTotal a) (fun _ _ h => h)
    (fun _ _ _ _ _ post => ⟨post.1, post.2.1⟩)

private theorem noIndex : Entries.put_contract (ready a)
    (fun xs i v h _ f => h.write xs i v = .ok f ∧ xs.Contents f (a.setIfInBounds i v)) :=
  FunctionTotal.consequence (putTotal a) (fun _ _ h => h) (fun _ _ _ _ _ post => post.2)

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready a))
  using [(writer.property, noSnapshot a), (reader.property, fetchTotal 1)]

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready a))
  using [(writer.property, noIndex a), (reader.property, fetchTotal 1)]

-- The second store writes i + 1. A reader expecting i + 2 cannot use it.
#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready a))
  using [(writer.property, putTotal a), (reader.property, fetchTotal 2)]

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (fun xs _ _ h => xs.Contents h a))
  using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (fun _ i _ _ => i < a.size))
  using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]

-- Check each allowance independently against the same two calls.
#guard_msgs (drop info) in
#check_failure (show FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready a)) (fun _ _ => 166) (fun _ _ => 1) from by
  ram_source_calls_intro
  ram_source_calls using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]
  all_goals exact Nat.le_refl _)

#guard_msgs (drop info) in
#check_failure (show FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready a)) (fun _ _ => 167) (fun _ _ => 0) from by
  ram_source_calls_intro
  ram_source_calls using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]
  all_goals exact Nat.le_refl _)

end ComplexityDocs.Verification.CurrentCalls
