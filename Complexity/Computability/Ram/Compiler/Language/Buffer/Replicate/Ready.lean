/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Buffer.Replicate
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation

/-!
# Readiness of scalar array replication

The initializing store uses the actual incoming heap and cursor. The postcondition
keeps the observation of the new array, the updated cursor and all old contents.
The cost certificate in `Buffer.Replicate` accounts for initialization.
-/

namespace Ram.LanguageCompiler.Buffer.Replicate

open Complexity.Language
open Complexity.Language.Buffer.Replicate

/-- A measured natural array allocation, including an empty array. -/
theorem replicateNat_arenaMeasured {w heapLimit depth cursor : Nat}
    (length initial : Nat) (heap : Heap)
    (lengthFits : length < 2 ^ w) (initialFits : initial < 2 ^ w)
    (capacity : cursor + length ≤ heapLimit) :
    ArenaMeasured program w heapLimit depth (program.body replicateNatId)
      (fun finish control finalCursor _ => ∃ target, control = .returned target ∧
        finalCursor = cursor + length ∧
        (Representation.array .nat).Rel (Array.replicate length initial) target finish.heap ∧
        Buffer.PreservesContents heap finish.heap)
      ⟨replicateNat_args length initial, heap⟩ cursor := by
  change ArenaMeasured program w heapLimit depth replicateNatBody _ _ _
  refine ArenaMeasured.alloc initialFits capacity ?_
  refine ArenaMeasured.ret lengthFits ?_
  exact ⟨(heap.alloc (τ := .nat) length initial).1, rfl, rfl,
    heap.alloc_contents (τ := .nat) length initial,
    fun {_} _ _ observed => observed.alloc (τ := .nat) length initial⟩

/-- A measured Boolean array allocation. The initial value has the same
word-range premise as the underlying allocation rule. -/
theorem replicateBool_arenaMeasured {w heapLimit depth cursor : Nat}
    (length : Nat) (initial : Bool) (heap : Heap)
    (lengthFits : length < 2 ^ w) (initialFits : ValueFits w (τ := .bool) initial)
    (capacity : cursor + length ≤ heapLimit) :
    ArenaMeasured program w heapLimit depth (program.body replicateBoolId)
      (fun finish control finalCursor _ => ∃ target, control = .returned target ∧
        finalCursor = cursor + length ∧
        (Representation.array .bool).Rel (Array.replicate length initial) target finish.heap ∧
        Buffer.PreservesContents heap finish.heap)
      ⟨replicateBool_args length initial, heap⟩ cursor := by
  change ArenaMeasured program w heapLimit depth replicateBoolBody _ _ _
  refine ArenaMeasured.alloc initialFits capacity ?_
  refine ArenaMeasured.ret lengthFits ?_
  exact ⟨(heap.alloc (τ := .bool) length initial).1, rfl, rfl,
    heap.alloc_contents (τ := .bool) length initial,
    fun {_} _ _ observed => observed.alloc (τ := .bool) length initial⟩

end Ram.LanguageCompiler.Buffer.Replicate
