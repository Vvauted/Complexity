# R27 independent author · 2026-12-20

## Before tactic trials

The independent client owns the source, theorem and baseline. The other
workstreams own reusable rules, automation and boundary probes. The
25/25/20/15/10/5 priorities favor reuse of execution evidence here.
Measure explicit proof steps and private adapters before replaying the
same contract. Freeze the complete input below, including the proof header.

```lean
/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange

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
```

## Verified baseline

Append the following proof and namespace close to the frozen header.

```lean
  arena_ready
  arena_read using seen, small as hi
  change i < a.size at hi
  have first : i < loads.length := by simpa only [seen.size_eq] using hi
  have indexFits := Nat.lt_trans first lengthFits
  have next : i + 1 < 2 ^ w := by omega
  arena_ready
  arena_read using seen, small as hj
  change i + 1 < a.size at hj
  have remaining : a[i] - 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (small i hi)
  arena_ready
  all_goals
    change a[i + 1] + 1 < 2 ^ w
    have lt : a[i + 1] < a[i] := of_decide_eq_true (by assumption)
    exact Nat.lt_of_le_of_lt lt (small i hi)

end Complexity.Language.Examples.PathSafety
```

The locked WSL check in the assigned private cache passed with
`LEAN_NUM_THREADS=1` and direct `lean -j2 -o` on
`Examples/Language/PathSafety.lean`. No aggregator or dependency build.
The source and statement matched the freeze verbatim.

* 15 nonblank proof lines after `by`, zero private adapters. Three
  `arena_ready` passes follow the execution, including both actual stores.
  Two `arena_read` callbacks repeat the same observation and range family.
  Both reads precede mutation.
* Two index normalizations and three explicit facts transport the first
  read bound through the descriptor length to the index and its successor.
  Without the index word fact the next callback encountered an operand goal.
* The decrement needs a separate range for the first store. Omitting it
  left a store goal distinct from the increment checks. One shared
  `all_goals` block converts the selected guard and bounds the increment
  by the donor at three use sites (addition, second store, return).
  No increment bound is needed on the other exit.
* The author supplies positive width, descriptor and cell ranges, an actual
  entry observation and a successful returning execution. No separate index
  hypothesis, spare bit or budget. Readiness alone proves neither existence
  nor the final contents, frame or runtime. No post-write load, call,
  allocation or loop was exercised. This client cannot establish support
  for those cases.

For replay, keep every binder and the generated body fixed. Compare the
two read callbacks and repeated range work first. A separate future
client could read after a write using a proved observation at the new heap.

## Phase two · first direct replay

The first `arena_path` invocation closed the exact `ArenaReady` goal with
zero residual goals. The only edits to the client were adding the
`Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic` import
and replacing the proof body with that one tactic. Reversing those two
edits in memory reproduced the frozen baseline.

| Author work | Baseline | Replay |
| --- | ---: | ---: |
| Nonblank proof lines after `by` | 15 | 1 |
| Explicit read callbacks | 2 | 0 |
| Index normalizations | 2 | 0 |
| Explicit local range or comparison facts (`have`) | 5 | 0 |
| Private adapters | 0 | 0 |

The selected-branch bound now needs no handwritten proof at any of its
three uses. All entry evidence and the successful execution remain
author obligations. The scope limits above still apply.

After syncing the frozen driver cache into the private WSL scratch,
the locked direct `lean -j2 -o` check passed in 6.566 s wall time
(5.957 s user, 2.128 s system), excluding setup, lock acquisition and
the separate axiom inspection. The original baseline had no isolated
Lean timing, so the comparison measures author work only.
Under the same lock, `#print axioms` on the imported `spill_ready`
reported only `propext`, `Classical.choice` and `Quot.sound`.
