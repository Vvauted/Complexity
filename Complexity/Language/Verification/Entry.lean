/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Verification

/-!
# Prove a generated source contract at a fixed initial heap

After applying a generated `_total_iff` and introducing the arguments,
heap and hypotheses, use `apply eval_of_triple`. The postcondition can
mention both heaps. The source triple still requires a terminating return
and excludes faults.
-/

namespace Complexity.Language

open scoped Std.Do Part.TotalCorrectness

/-- Start a source triple from the input already fixed by the contract.
The continuation sees its actual value and final heap. -/
theorem eval_of_triple {α : Type} {action : ExceptT Fault (StateT Heap Part) α}
    {initial : Heap} {post : α → Heap → Prop}
    (triple : ⦃fun h => ⌜h = initial⌝⦄ action ⦃⇓ value h => ⌜post value h⌝⦄) :
    ∃ value finish, action initial = Part.some (.ok value, finish) ∧ post value finish :=
  (triple_iff_eval _ _ _).mp triple initial rfl

end Complexity.Language
