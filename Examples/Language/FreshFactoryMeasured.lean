/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.FreshView
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# Measuring the fresh buffer constructor

Reuse the source postcondition at the final heap. The cursor advances
by the initialized length, even though the return copies only a view.
-/

namespace Complexity.Language.Examples.FreshView

open Ram.LanguageCompiler

/-- Body charge for allocation and return, excluding function entry. -/
def fillSteps (n : Nat) : Nat :=
  14 * n + 18 + (2 * fieldCount (.buffer .nat) + 2)

/-- The measured body returns the initialized view at the advanced cursor. -/
theorem fill_measured {w limit cursor n v : Nat} {heap : Heap}
    (nFits : n < 2 ^ w) (vFits : v < 2 ^ w) (capacity : cursor + n ≤ limit) :
    ArenaMeasured Factory.program w limit 0 Factory.fillBody
      (fun finish control last steps => ∃ xs, control = .returned xs ∧
        last = cursor + n ∧ steps ≤ fillSteps n ∧ xs.Contents finish.heap (Array.replicate n v))
      ⟨Factory.fill_args n v, heap⟩ cursor := by
  have total := FunctionTotal.wp fill_total (Factory.fill_args n v) heap trivial
  apply ArenaReturns.observe total
  ram_source_arena_walk using total as tailTotal
  exact Nat.le_refl _

end Complexity.Language.Examples.FreshView
