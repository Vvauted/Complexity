# R57 elementary source equations

## Design

Use the existing six elementary access proofs and the two standalone
rotation contracts. Keep the representation, uniqueness, separation,
search and frame arguments. Open only the selected generated equation
with `rw`. Check whether the standard `source_eval` simp set can use the
local facts without an ordered list. Isolate reverse comparisons and
remove evidence in separate rejection checks. No new source tactic or
public Lean change is part of this probe.

Checks run in isolated WSL scratch `agents/r57-base` with the pinned
public imports, slot 1 exclusive lock for each Lean invocation,
`LEAN_NUM_THREADS=1` and `lean -j2`. No changes to resource settings.

## Elementary branches

After `rw [Implementation.splay_eq]`, `simp [source_eval, *]` closed
`nil`, `of_eq`, `left_nil` and `left_eq`. The existing projections from
`Rep.node_iff` were local, as was the actual rotation result in the
matching-child case. The child becomes the returned root at the heap
provided by that result. Neither the frame argument nor the search
certificate was delegated to simp.

The only remaining goals started with `if query < key id then …` in
`right_nil` and `if query < key x then …` in `right_eq`. The hypotheses
were respectively `key id < query` and `key x < query`. A focused rerun
using `simp (disch := omega) [source_eval, *]` left both tests unchanged.
A discharger alone did not select the negative comparison.

Adding a conditional comparison lemma sufficed in both right branches.
Both `simp (disch := assumption) [source_eval, *, Nat.not_lt_of_gt]`
and the following shorter proof passed.

```lean
rw [Implementation.splay_eq]
simp [source_eval, *, Nat.not_lt_of_gt]
```

The matching direction proves the premise of the conditional rewrite.
No local comparison, read or rotation proof is named. No simplifier loop
occurred in these cases. In separate `fail_if_success solve` checks,
clearing root nonzero in `of_eq`, direction in `right_nil`, or either
child nonzero or the rotation equation in `right_eq` prevented closure.
An opaque representation still needs its relevant projections.

## Standalone rotation equations

The access contracts in `Rotation.lean` used the additional focused
import `Complexity.Language.Eval.Simp`. Opening the respective generated
`Implementation.rotateRight_eq` or `Implementation.rotateLeft_eq` once
and running `simp [source_eval, *]` sufficed for both. A separate left
rotation probe also accepted evidence presented last write first.
The actual chain still runs from the initial heap to `between`, then
from `between` to `finish`. Removing the middle read or either write
individually blocked right rotation. Generalizing the input heap of the
second write alone blocked left rotation.

The array-level `rotateRight_eval` proof already obtains both stores,
transports the untouched right contents across the first write and
retains the left frame across the second. In its execution subgoal
the context contains `observedLeft`, `observedRight`, index bounds and
`childValue`. Plain simp leaves a read. A scratch selection probe picked
the generic read rule with `assumption` and warned about diagnostic
traces and unused fallback branches. A separate direct check without
that discharger left `initial.read left root` unresolved and warned that the read
rule was unused. Use the following local proof with those observations.

```lean
rw [Implementation.rotateRight_eq]
simp (disch := assumption) [source_eval, *, Buffer.Contents.read]
```

It reuses current contents and the matching bounds without explicit
read projections. Removing the initial right observation prevents
closure even with the later observation on `between` available.

## Ordinary proof checks

The final direct rotation and elementary control files passed without
warnings. Scratch `#print axioms` on `rotateRight_eval`,
`rotateLeft_eval_of_accesses`, `AccessResult.right_nil` and
`AccessResult.right_eq` reported only `propext`, `Classical.choice`
and `Quot.sound`. Ordinary simp suffices for the elementary proofs with
the local rules above. These checks cover no recursive descent.

## Public replay migration

After the separate migration assignment, the public r57-pass2 build
was tested via `Complexity.Language.Eval.Replay`. Both complete scratch
modules passed before the Windows edit. Each of the six elementary
execution goals used just `source_replay Implementation.splay_eq`.
The two rotation access proofs used their own generated equations,
including the left rotation directly. No hints, preprocessing or
private adaptation were added. The existing representation projections
and rotation contracts still supply the mathematical path. The array
proofs continue to reuse those access contracts and the original
disjointness and frame proofs.

A separate negative run produced five explicit replay failures.

| Evidence withheld or disconnected | First residual |
| --- | --- |
| Root nonzero in `of_eq` | `if id = 0 then …` |
| Search direction in `right_nil` | `if query < key id then …` |
| Rotation result in `right_eq` | `Implementation.rotateLeft left right x heap` |
| Middle read in right rotation | `initial.read right child` |
| Input heap of the second left-rotation store generalized only in its proof | `between.write left child root` |

Thus even an available successful store at an unrelated heap leaves the
current store open. Neither an execution equation nor the returned root
can be recovered from a frame alone.

Final copies of both changed files passed individually against the
pinned public modules with slot 1 and no Lean warnings. Scratch-only
`#print axioms` reported exactly `propext`, `Classical.choice` and
`Quot.sound` for each of the six access theorems, both rotation access
theorems and both array-level rotation theorems. The scoped diff check
reported only Git's working-tree line-ending notices. Shared rebuilding
and downstream integration remain with the coordinator.
