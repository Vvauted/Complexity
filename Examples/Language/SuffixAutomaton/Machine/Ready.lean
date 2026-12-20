/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Checks
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Complexity.Language.Tactic.Observations

/-!
# Word ranges for the selected extension path

The entry observation supplies table contents, room for two fresh rows
and a bound on each stored value. The path proof uses the view length
at this heap and follows the actual successful execution.
-/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Each successful extension round is word-safe at the fixed cursor. -/
theorem bodyReady {xs : Buffer .nat} {last f b p q w limit cursor : Nat} {h : Heap}
    {a : Table} (seen : Seen xs f a h) (old : last < f) (binary : b < 2)
    (pos : p ≤ f) (target : q < f) (width : 4*xs.length+4 < 2^w)
    : Checks w limit cursor Body (entry xs last f b p q h) := by
  simp only [entry, view_symm_apply]
  intro t ctrl e ok
  with_observations [seen] => arena_path +reduceBindings

end Complexity.Language.Examples.SuffixAutomaton
