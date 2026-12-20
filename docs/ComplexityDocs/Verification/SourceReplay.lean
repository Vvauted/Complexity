/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Replay
import Examples.Language.SegmentBeats.Machine.Source

/-!
# Replay a source update

[Correctness guide](ComplexityDocs/Verification.html) · [Manual](ComplexityDocs.html)

A range update reads a node's largest and second largest values. When
`action` selects branch 1, the helper `Beats.lower` writes the new maximum
and sum. Its checked equation `update.eval` records both the returned sum
and the heap after the second store.

Use `source_replay f_eq` to open the selected source equation once and
use local observations. Here `using [reads, update.eval]` exposes the two
proof fields of a conjunction and supplies the helper's result at the
current heap. The rule `route_eval` connects the dispatch call to `action`.
The local equality `cut` then selects the update branch.

## Reads after a recursive call

In a [double rotation](##Examples.Language.Splay.CorrectnessRight)
the first rotation returns a new representation. The next branch
reads a link on that new heap. The entry representation still
justifies the earlier tests. Use both at the point of replay.

```lean
expose_observations [represented, first] simp [Tree.rotateLeft_node, Rep.node_iff]
source_replay Implementation.splay_eq
```

Here `first` is the composed change through the first rotation.
`Rep.node_iff` exposes successful reads at the heap of each
representation. Omitting the post-rotation observation leaves the
last read unresolved. The author still chooses the rotations and
justifies the ordering, root changes and physical separation.
-/

namespace ComplexityDocs.Verification.SourceReplay

open Complexity.Language Complexity.Language.Examples.SegmentBeats

/-- Replay the update only when the reads and helper agree on the input heap. -/
theorem replayCut {t : Views} {B p lo hi ql qr cap x a s : Nat} {h f : Heap}
    (reads : h.read t.mx p = .ok x ∧ h.read t.snd p = .ok a)
    (cut : action lo hi ql qr cap x a = 1) (update : Lower t B p cap h s f) :
    Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap h = Part.some (.ok s, f) := by
  fail_if_success source_replay Beats.chmin_eq using [reads] simp [route_eval]
  fail_if_success source_replay Beats.chmin_eq using [reads, update.eval, Nat.le_refl _]
    simp [route_eval]
  source_replay Beats.chmin_eq using [reads, update.eval] simp [route_eval]

/-!
The first check omits the helper equation. The second leaves an observation
parameter open. Supply determined evidence for every selected observation.
Replay also uses eligible local facts outside the hint list.

When the required equations are already local and the context is small,
`rw [f_eq]` followed by `simp [source_eval, *]` is often enough. Prefer that
short proof for a direct chain of reads and writes. Use explicit simp
arguments if unrelated local equalities could rewrite the goal.
-/

end ComplexityDocs.Verification.SourceReplay
