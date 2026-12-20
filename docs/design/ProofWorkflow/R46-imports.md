# R46 Splay resource imports

## Design and baseline

Keep the descent and both projections in `Examples.Language.SplayWorkDepth`.
Give it one example dependency, `Splay.ResourceBasics`, and retain its direct
compiler tactic import. Both old import paths expose the paired module.
Putting the two original theorem names beside the projections keeps them
available from the paired import alone without an import cycle.

At `7146672`, `Splay.Depth` imported `Splay.Cost` and the paired module imported
`Splay.Depth`. A scratch import of the paired module resolved every public
declaration in those three files. The saved `baseline/Check.lean` and
`baseline/imports.log` in the isolated WSL directory
`~/complexity-loop-night/agents/r46-imports` record the signatures and
the axiom audit. The two empty-tree bounds, the two original bounds,
the pair and both projections used only `propext`, `Classical.choice` and
`Quot.sound`. The historical rebuild was interrupted on request.

## Author workflow

An existing caller can still apply `splay_costBound_at key query tree` or
`splay_depthBound_at key query tree`. Each proof applies its corresponding
`_of_workDepth` theorem directly. A caller needing both can keep
`splay_workDepth_at key query tree` and use its `.cost` and `.depth`.
The old paths now expose both resources, including the paired tactics.

The shared file retains the compiler coefficients, heap-indexed precondition,
rotation and empty-tree proofs, height bound and node-count comparison.
The separate cost proof's private `local_allowance`, `layer_allowance` and
`recursive_layer_le` disappear with its descent. No replacement adapter is
needed. The paired proof still uses `rightPair`, `leftPair`, `layerRoom` and
`recursiveRoom`. Its branch choices, represented reads, progress arguments,
compiler arithmetic and projection proofs are unchanged.

## Validation and scope

The isolated `new` directory used the public pinned WSL Lean path with
the scratch modules first. Each file ran separately with `LEAN_NUM_THREADS=1`
and `flock "$HOME/.complexity-loop-build.lock" timeout 113 lean -j2 -o …`.
The lock was released between files. The following checks passed on the
compatibility snapshot before the arithmetic handoff.

* `Splay.ResourceBasics`, `SplayWorkDepth`, `Splay.Cost` and `Splay.Depth`
  elaborated in that order. The paired proof and its private helpers were
  untouched in the scoped diff.
* `Splay.Compiled` used the original names for the invocation bounds.
  Rebuilding `Splay.Sequence` against it let `Splay.Complete.Space` use
  the paired result and the node-count comparison with that same dependency
  chain. All three checked without source changes.
* `new/Check.lean` imported only `Examples.Language.SplayWorkDepth`.
  All original public names resolved. The `#print axioms` reports in
  `new/imports.log` for the empty cases, original names, paired theorem
  and projections each list only `propext`, `Classical.choice` and `Quot.sound`.

The extra scratch negative controls are inconclusive. Applying the cost
theorem to a budget one instruction short reached Lean's recursion limit.
A scratch retry with restricted unfolding failed to parse the nested
`have`. The depth control did not run. Testing stopped at handoff, with
no changes to the example proofs for these probes.

The bounds remain conditional on successful realization at the represented
entry heap. Callers still supply the actual tree representation, independent
source totality, ranges and launch capacity. The outer frame and distinct
address accounting remain separate. Shared builds, the aggregate import and
subsequent tactic changes are outside this isolated check.
