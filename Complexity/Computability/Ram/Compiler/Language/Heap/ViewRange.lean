/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution

/-!
# Word range of a represented view

Object storage bounds the whole view including its offset. The stack
capacity of the selected invocation bounds the shared heap limit. These
facts suffice for the length argument, including an empty view.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {w limit : Nat} {placement : Nat → Word w} {h : Heap}
    {entry : Source.State w} {kind : CellTy} {view : Buffer kind}

/-- The complete borrowed interval fits in shared storage. -/
theorem HeapRep.view_extent_le (memory : HeapRep placement limit h entry)
    (valid : view.Valid h) : view.offset + view.length ≤ limit := by
  obtain ⟨_, found, extent⟩ := valid
  have stored := (memory.objects found).2
  simp only [Array.length_toList, objectWords, Array.size_map] at stored
  omega

/-- Obtain the descriptor length's word bound once per represented view.
The same bound works for any legal index in the view. -/
theorem HeapRep.view_length_lt {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {depth : Nat} (memory : HeapRep placement limit h entry)
    (valid : view.Valid h) (capacity : FunctionCapacity program fn w depth limit) :
    view.length < 2 ^ w := by
  have := memory.view_extent_le valid
  have := capacity.stackCapacity
  omega

end Ram.LanguageCompiler
