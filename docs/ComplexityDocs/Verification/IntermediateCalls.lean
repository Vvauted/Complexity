/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.CallBudget

/-!
# Updating a cell between calls

[Verification](ComplexityDocs/Verification.html) ·
[Call inputs](ComplexityDocs/Verification/CallInputs.html)

The writer returns the index it touched. The caller increments a local copy
and stores the new payload at that index. The reader must see the second
store even though both calls use the same buffer handle.
-/

namespace ComplexityDocs.Verification.IntermediateCalls

open Complexity.Language Ram.LanguageCompiler

source_program Entries where
  def put (xs : Buffer Nat) (i : Nat) (v : Nat) : Nat := do
    xs.set i v
    return i
  def fetch (xs : Buffer Nat) (i : Nat) : Nat := do
    let n ← xs.get i
    return n
  def checkCell (xs : Buffer Nat) (i : Nat) (v : Nat) : Nat := do
    let j ← put xs i v
    let mut next := j
    next := next + 1
    xs.set j next
    let n ← fetch xs j
    return n

/-!
## Prove the source result

Name the two reached heaps `mid` and `final`. The domain supplies two
successful stores. Neither a separate read fact nor a budget is required.
The offset for the reader makes its expected payload explicit.
-/

variable (mid final : Heap)

private theorem putTotal : Entries.put_contract
    (fun xs i v h => h.write xs i v = .ok mid)
    (fun _ i _ _ j f => j = i ∧ f = mid) := by
  apply FunctionTotal.of_wp
  intro args h written
  apply (TotalWP.seq_iff _ _).mpr
  apply TotalWP.write written
  apply (TotalWP.ret_iff _).mpr
  exact ⟨rfl, rfl⟩

private theorem fetchTotal (offset : Nat) : Entries.fetch_contract
    (fun xs i h => h = final ∧ h.read xs i = .ok (i + offset))
    (fun _ i h n f => n = i + offset ∧ f = h) := by
  apply FunctionTotal.of_wp
  rintro args h ⟨_, read⟩
  apply TotalWP.read read
  apply (TotalWP.ret_iff _).mpr
  exact ⟨rfl, rfl⟩

private def ready (xs : Buffer .nat) (i v : Nat) (h : Heap) : Prop :=
  h.write xs i v = .ok mid ∧ mid.write xs i (i + 1) = .ok final

private theorem checkTotal : Entries.checkCell_contract (ready mid final)
    (fun _ i _ _ n f => n = i + 1 ∧ f = final) := by
  apply FunctionTotal.of_wp
  rintro args h ⟨first, second⟩
  apply TotalWP.call (putTotal mid)
  · exact first
  rintro j f ⟨rfl, same⟩
  subst f
  apply TotalWP.letPrim
  apply (TotalWP.seq_iff _ _).mpr
  apply TotalWP.assign
  apply (TotalWP.seq_iff _ _).mpr
  apply TotalWP.write second
  apply TotalWP.call (fetchTotal final 1)
  · exact ⟨rfl, Heap.read_write second⟩
  rintro n g ⟨eq, rfl⟩
  apply (TotalWP.ret_iff _).mpr
  exact ⟨eq, rfl⟩

/-!
## Infer work and depth

The first postcondition identifies both the index and the heap needed
for the intervening store. The driver follows the assignment and store,
then uses the write to prove the input to the reader, just as `Heap.read_write`
did above. Supply one pair per call, in execution order.
-/

private def writer := function_budget% Entries.program Entries.putId
private def reader := function_budget% Entries.program Entries.fetchId

private def budget := function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready mid final))
  using [(writer.property, putTotal mid), (reader.property, fetchTotal final 1)]

example : (budget mid final).work = 167 := rfl
example : (budget mid final).depth = 1 := rfl

/-!
Initialization adds two to the body work of 165. The calls reuse one level. Check the same derivation directly
at the inferred prices and try lowering each by one. These checks concern
the structural derivation. They do not assert a lower bound on all runs.
-/

example : FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready mid final)) (fun _ _ => 167) (fun _ _ => 1) := by
  ram_source_calls_intro
  ram_source_calls using [(writer.property, putTotal mid), (reader.property, fetchTotal final 1)]
  all_goals exact Nat.le_refl _

#guard_msgs (drop info) in
#check_failure (show FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready mid final)) (fun _ _ => 166) (fun _ _ => 1) from by
  ram_source_calls_intro
  ram_source_calls using [(writer.property, putTotal mid), (reader.property, fetchTotal final 1)]
  all_goals exact Nat.le_refl _)

#guard_msgs (drop info) in
#check_failure (show FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready mid final)) (fun _ _ => 167) (fun _ _ => 0) from by
  ram_source_calls_intro
  ram_source_calls using [(writer.property, putTotal mid), (reader.property, fetchTotal final 1)]
  all_goals exact Nat.le_refl _)

/-!
The previous heap and a different payload both fail at the reader.
Keeping only the heap equality from the writer loses the index needed for the store.
-/

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready mid final))
  using [(writer.property, putTotal mid), (reader.property, fetchTotal mid 1)]

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready mid final))
  using [(writer.property, putTotal mid), (reader.property, fetchTotal final 2)]

private theorem heapOnly : Entries.put_contract
    (fun xs i v h => h.write xs i v = .ok mid)
    (fun _ _ _ _ _ f => f = mid) :=
  FunctionTotal.consequence (putTotal mid) (fun _ _ h => h) (fun _ _ _ _ _ post => post.2)

#guard_msgs (drop info) in
#check_failure function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready mid final))
  using [(writer.property, heapOnly mid), (reader.property, fetchTotal final 1)]

end ComplexityDocs.Verification.IntermediateCalls
