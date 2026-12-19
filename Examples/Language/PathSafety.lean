/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

/-!
# Moving one unit of load to a lighter right neighbor

The second address depends on the first index. The receiver may already
hold a maximal word, but the transfer only happens below the donor's load.
-/

namespace Complexity.Language.Examples.PathSafety

open Ram.LanguageCompiler

source_program Balancer where
  def spill (loads : Buffer Nat) (i : Nat) : Nat := do
    let donor ← loads.get i
    let j := i + 1
    let receiver ← loads.get j
    if receiver < donor then
      let remaining := donor - 1
      let increased := receiver + 1
      loads.set i remaining
      loads.set j increased
      return increased
    else
      return receiver

/-- A successful invocation needs no additional reservation. Index validity
comes from the reads and increment headroom from the selected branch. -/
theorem spill_ready {w limit depth cursor : Nat} {loads : Buffer .nat} {i : Nat}
    {heap : Heap} {a : Array Nat} {finish : State [.buffer .nat, .nat]} {out : Nat}
    (positive : 0 < w) (lengthFits : loads.length < 2 ^ w)
    (seen : loads.Contents heap a) (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w)
    (run : Exec Balancer.program Balancer.spillBody
      ⟨Balancer.spill_args loads i, heap⟩ finish (.returned out)) :
    ArenaReady run w limit depth cursor cursor := by
  arena_path

end Complexity.Language.Examples.PathSafety
