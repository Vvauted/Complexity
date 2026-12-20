/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Checks
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Complexity.Language.Tactic.Observations

/-!
# Word safety for a successful suffix automaton round

The first hint, `seen`, exposes the table contents on the entry heap, room for
two fresh rows and the bound on every stored value. The second hint,
`seen.contents.size_eq`, identifies the table size with the buffer length in
the width hypothesis. Together they bound loaded values and derived addresses.

The caller still establishes `Seen` at entry and proves its preservation for
later rounds. This check assumes a successful execution of the current body.
-/

namespace Complexity.Language.Examples.SuffixAutomaton.PathReplay

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The selected path of the extension body is word-safe at the fixed cursor. -/
theorem bodyReady {xs : Buffer .nat} {last f b p q w limit cursor : Nat} {h : Heap}
    {a : Table} (seen : Seen xs f a h) (old : last < f) (binary : b < 2)
    (pos : p ≤ f) (target : q < f) (width : 4*xs.length+4 < 2^w)
    : Checks w limit cursor Body (entry xs last f b p q h) := by
  simp only [entry, view_symm_apply]
  intro t ctrl e ok
  with_observations [seen, seen.contents.size_eq] =>
    arena_path +reduceBindings

end Complexity.Language.Examples.SuffixAutomaton.PathReplay
