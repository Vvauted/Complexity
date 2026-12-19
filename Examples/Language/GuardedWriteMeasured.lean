/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.GuardedWrite
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# A measured conditional write from the source theorem

The source theorem proves that the index is in bounds. The measured
proof needs ranges for the view, its read and the replacement. The two
closed comparisons left by the walk use the inferred function price
with the enclosing function's two initialization instructions removed.
-/

namespace Complexity.Language.Examples.GuardedWrite

open Ram.LanguageCompiler

/-- The function charge includes initialization. -/
def replacePrice := function_cost% Implementation.program Implementation.replaceId

/-- The measured core carries the same return, actual new contents
and frame as the independently established source theorem. -/
theorem replace_measured {w limit cursor : Nat} {xs : Buffer .nat} {i v : Nat}
    {heap : Heap} {a : Array Nat}
    (seen : xs.Contents heap a) (hi : i < a.size)
    (lengthFits : xs.length < 2 ^ w) (valueFits : v < 2 ^ w)
    (cells : ∀ value, heap.read xs i = .ok value → value < 2 ^ w) :
    ArenaMeasured Implementation.program w limit 0 Implementation.replaceBody
      (fun finish control final steps => ∃ value, control = .returned value ∧
        final = cursor ∧ steps ≤ replacePrice.val - 2 ∧ effect a xs i v heap value finish.heap)
      ⟨Implementation.replace_args xs i v, heap⟩ cursor := by
  have total := FunctionTotal.wp (replace_total a)
    (Implementation.replace_args xs i v) heap ⟨seen, hi⟩
  apply ArenaReturns.observe total
  ram_source_arena_walk using total as tailTotal
  all_goals decide

end Complexity.Language.Examples.GuardedWrite
