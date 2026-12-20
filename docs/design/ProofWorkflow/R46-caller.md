# R46 paired splay caller

## Design and ownership

The coordinator owns arithmetic automation. The resource author supplied
the compatibility projections. This change uses the public tactic in
`Examples/Language/SplayWorkDepth.lean` and preserves those projections.
The 25/25/20/15/10/5 planning reference puts this task mainly under proof
reuse and call composition. The existing representation supplies the
heap observations, so this caller needs no new frame rule.

## What the author supplies

In the left-left branch a recursive call uses the represented grandchild
and two right rotations can contribute work. The mixed paths use both
rotation certificates. Work must include the recursive body and dispatch
while depth must allow reuse of a frame across sequential calls.
The author still chooses the branch, extracts child reads and subtrees,
proves decrease in node count, proves search progress, and supplies the
recursive hypothesis. The remaining `simp_all only` on each recursive
path proves the actual call precondition from the representation and
argument projections. It does not simplify a cost comparison.

All node paths now use `ram_source_bounds` with explicit
`simp [splayDepthBound, Tree.height]`. The author no longer gives a result
width equality, expands primitive and memory prices, or chooses which
call to split. The two maximum inequalities use the same symbolic
`rotationBodyBound` as the rotation certificates. Keeping this term
intact avoids normalizing both the inequalities and each path.

The existing private `rightPair` and `leftPair` package the two rotation
results. The existing `layerRoom` checks the static allowance against
the generated body size. `recursiveRoom` scales progress by the layer
coefficient. The initial allowance and the empty-tree comparison still
use explicit arithmetic. No new helper or local tactic hides any setup.
The bounds remain conditional on successful realization. Termination,
safety, and the external invocation frame remain separate.

## Checks

Used isolated WSL scratch under `agents/r46-caller` with the shared
pinned public `LEAN_PATH`, `LEAN_NUM_THREADS=1`, and the exclusive
`$HOME/.complexity-loop-build.lock` for each `lean -j2` invocation.
The standalone left-left branch in `Left.lean` passed with the recursive
hypothesis as input and the maximum unfolded in its budget. The full
proof instead shares the two maximum inequalities across branches.

The copied `SplayWorkDepth.lean` passed with the existing limits and
scratch-only `#print axioms` commands for `splay_workDepth_at`,
`splay_costBound_of_workDepth`, `splay_depthBound_of_workDepth`,
`splay_costBound_at`, and `splay_depthBound_at`. Each reported only
`propext`, `Classical.choice`, and `Quot.sound`. Neither check produced
a failing goal. Shared builds and downstream checks belong to the coordinator.
