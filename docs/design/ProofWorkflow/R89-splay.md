# R89 • Splay representation handoffs

**Recommendation.** Keep the existing frame rules. The repeated work is turning
a specific successful recursion or rotation into a represented change, then
extracting the reads needed by the next source step. A generic outside-row
rule would miss the important read inside the changed footprint.

## Two paths through the recursive result

* In `CorrectnessRight.lean`, `AccessResult.zig_zig_right`,
  the recursive output supplies `nextRep`, `recTrace.inorder_eq` and
  `recFrame`. These form a change from `inner` to `next`.
  `replace_right` writes the returned root at y. `rebuild_right` lifts
  the child to z without a store because its root is still y. After the
  first left rotation the tree is `node y (node z a b) next`. Both cases
  unpack `firstRep` for the same fact
  `afterFirst.read right y = .ok (root next)`. Extract it once before
  splitting, as the left-left proof already does for its mirror. An
  outside frame cannot justify this read. The nil case stops here and
  the node case uses the actual nonzero x and a second rotation.
* In `CorrectnessLeft.lean`, `AccessResult.zig_zag_left` instead writes
  y's right link and, for `next = node x b c`, rotates y left.
  `child.trans ⟨rotatedChild, Tree.inorder_rotateLeft _, rotationFrame⟩`
  gives the change to `node x (node y a b) c`. Now z's left link must
  be written at `afterChild`. Only the resulting `afterRootUpdate`
  represents the input to the right rotation at z. Composing again gives
  the frame for `node x (node y a b) (node z c d)`. Equal inorder alone
  would wrongly permit skipping the reconnect. The nil branch legitimately
  rebuilds with an unchanged root.

## What can be mechanical

`Heap.Change.trans` already requires matching intermediate heaps and models
and rewrites the footprint using the conserved observation.
`BufferTree.Change` specializes this to inorder and physical link cells.
Its `nodup`, `replace_*` and `rebuild_*` already transport uniqueness,
lift child frames and distinguish actual writes from same-root reuse.
`Rep.frame` handles separated trees, including offsets in a shared object.

The narrow opportunity is to package the existing rotation output with its
inorder lemma at the producer, retaining the evaluation equation beside
the change. Likewise project the recursive change once while keeping
`recEval` and the full trace. Then use existing composition, uniqueness
transport and node projections at the resulting heap. A helper requiring
the caller to pass representation, equality and frame separately each time
would merely relocate the tuple. Keep the old public results available.

Leave the search inequalities, nil correspondence, rotation order, real
store equations, initial uniqueness and three view separations explicit.
Reject disconnected heaps, a changed root without a write, and stale reads
inside the footprint. These are review criteria, not executed tests.

## Complete verification boundary

`Sequence.lean` carries the final representation, conserved inorder and node
count into the next invocation and records the trace, frame and instruction
bound separately. `Complete/Semantics.lean` uses that representation with
actual memory evidence to read the returned key and uses the frame with
key/link separation to preserve key contents. Preserve that distinction.
The trace still supplies focus and rotation accounting. A change alone
cannot supply search depth, amortized cost, word fits or launch capacity.
`Complete/Result.lean` needs these on the same history.

The initial review above was read-only.

## Private producer and replay trials

Both original theorem heads, including the full `AccessResult` premises and
conclusions, checked in isolated WSL slot 2 at unchanged settings. The
rotation proofs still performed the original two writes through `between`.
I changed the result of each producer to

```lean
∃ finish, Implementation.rotateLeft left right x heap = Part.some (.ok y, finish) ∧
  Change key keys left right heap (.node x a (.node y b c)) finish
    ((Tree.node x a (.node y b c)).rotateLeft)
```

The right rotation used the mirror shape. Each producer added the
corresponding inorder identity to its existing proof. Both old statements
checked by projecting the equation, `change.represented` and `change.frame`.
One elimination of `AccessResult` returned the actual recursive equation,
the original `SplayTrace` indexed by search focus and depth, and
`⟨rep, trace.inorder_eq, frame⟩` as a change at the same endpoints.
This last step only packages facts. The useful producer improvement is
that `rebuilt.trans firstStep`, `child.trans rotation` and
`rebuilt.trans last` need no new inorder argument at the caller.

**Ordinary Lean.** Both descents passed. Right-right obtained
`afterFirst.read right y = .ok (root next)` once before the split from
`(Rep.node_iff.mp first.represented).2.2.2.1`. Left-right used the
recursive representation for nonzero x. The first scratch draft retained
an obsolete `finalRep` identifier in the right-right conclusion. Replacing
it with `result.represented` resolved the error.

**Selected observations.** Both descents also passed with only the old
child representation explicitly projected from the parent for replacement.
In both right-right replay branches I used

```lean
expose_observations [represented, first] simp [Tree.rotateLeft_node, Rep.node_iff]
source_replay Implementation.splay_eq
```

Left-right used `[represented, changed]` with `[Rep.node_iff]`, where
`changed` is the recursive change. These selections recovered entry
reads, nonzero facts and, in right-right, the post-rotation read without
manual extraction. `Observations.selectFacts` projects immediate proof
fields. `expose_observations` additionally rewrites selected types and
splits conjunctions, retaining the originals. Replay alone collects
visible equations and comparisons. Its `using` selects immediate fields.
The arena walk's `readEvidence?` matches a width and heap against a RAM
`HeapRep`. It does not project tree links.

**Refusals.** In both right-right branches, exposing only the initial,
rebuilt and recursive representations failed to replay without the
observation at `afterFirst`. In nonempty left-right, `rootUpdate` could
not prove `afterUpdate.write left z x = .ok afterRootUpdate` because
the write starts at `afterChild`. The disconnected `child.trans rebuilt`
also failed. All were checked with `fail_if_success`.

The final combined check passed. `#print axioms` reported only
`propext`, `Classical.choice` and `Quot.sound` for both producer proofs,
both legacy projections, the recursive elimination and all four descent
proofs. No public Lean changes. Prefer existing selected observations
over new automation here. The author still chooses the correct phase,
shape lemma, child and store, and proves the trace and separations.

## Approved integration

`RotationTree` now proves `rotateLeft_change` and `rotateRight_change`
using the original access and store proofs. The old `*_rep` signatures
are projections. `CorrectnessBasic` adds `AccessResult.effect` on the
actual existential witnesses. It retains the equation and indexed trace.
The elementary proofs are unchanged.

All four recursive proofs now compose changes. Each explicitly selects
the old child for replacement, transports uniqueness with `Change.nodup`
and replays with observations from the entry and either the first rotation
(zig-zig) or recursive change (zig-zag). There is no additional extraction
of a key, nonzero identifier or remaining link for replay. The caller still
chooses rotations, disjointness evidence and the actual store or same-root
rebuild, splits on the returned shape and establishes search focus and depth.

The first right-left migration left an old pattern binding the inorder
equality as `rotationFrame` where the outside frame from `afterRootUpdate`
to `finish` was required. Keeping the change intact and using
`rebuilt.trans last` resolved this.

Private slot 2 compiled the four complete files in dependency order with
the pinned public dependencies and private oleans. `cmp` matched each
checked source to Windows. A separate import of both sides reported only
`propext`, `Classical.choice` and `Quot.sound` for both change producers,
both compatibility theorems, `AccessResult.effect` and all four descents.
No shared builds or downstream complete-result checks were run here.

An unguarded scratch variant of the integrated right descents produced
three distinct errors. In the nil right-right branch, replacing the first
rotation's observation with earlier phases left replay at
`match afterFirst.read right y with …`. For right-left, `rootUpdate`
proved a right-link write from `afterChild` and was rejected for
`afterUpdate.write right z x = .ok afterRootUpdate`. Finally,
`child.trans rebuilt` required the next change to start at `afterUpdate`
on `node y (node x b c) d`. The offered parent change started at
`heap` on `node z a (node y inner d)`.
