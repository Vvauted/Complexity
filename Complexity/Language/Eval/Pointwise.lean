/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Verification

/-!
# Total contracts for individual source calls

A successful evaluation fixes both the returned value and the reached heap
at one argument environment and initial heap.
-/

namespace Complexity.Language

/-- Use a successful evaluation as a total contract at exactly its entry. -/
theorem FunctionTotal.of_eval_at {signatures : List Signature} {program : Program signatures}
    {fn : Fin signatures.length} {args : Env signatures[fn].params} {heap : Heap}
    {value : Value signatures[fn].result} {finish : Heap}
    (success : program.eval fn args heap = Part.some (.ok value, finish)) :
    FunctionTotal program fn (fun actual initial => actual = args ∧ initial = heap)
      (fun _ _ result final => result = value ∧ final = finish) :=
  FunctionTotal.iff_eval.mpr fun
    | _, _, ⟨rfl, rfl⟩ => ⟨value, finish, success, rfl, rfl⟩

end Complexity.Language
