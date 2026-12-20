# R56 splay work and depth

## Design

Use the existing paired splay theorem and both published projections.
Retain the representation proof, recursive hypotheses, all four
search-depth progress proofs, the rotation comparisons and `layerRoom`.
Preserve the source and resource domains, coefficients, stack bound and
the existing elaboration limits. The coordinator owns arithmetic changes.
The consumer tests whether the shared comparison step can apply the
symbolic layer cost to progress and cover the initial allowance.

First remove `recursiveRoom`, `initialAllowance` and their applications
in isolated scratch. Inspect base and recursive comparisons. After the
public update, check the unchanged statement with strict call inputs
and test missing progress, insufficient progress and missing allowance.
Use serial WSL Lean checks with the shared lock and public pinned path.

## Initial probes

Without the helpers, the original public arithmetic left work open on
the root hit, both empty-child cases and both child hits. The target
was a sum of instruction charges, including the actual rotation for a
child hit, bounded by one layer times the search depth plus one unit
of depth. Applying the call-input tactic to an unresolved arithmetic
goal hit the recursion limit. No settings were changed.

The first updated probe closed these base comparisons. Before the
call-input step, each recursive branch still had its normal call
precondition and a budget. Running arithmetic directly showed that
the right-right case retained the unscaled search-depth comparison
and distributed products, but lacked the link between the scaled
child and parent. No depth comparison remained.

The isolated former recursive inequality succeeded with `ram_bound`.
It failed without the fixed allowance, without progress, or with only
`smaller ≤ whole`. The scratch proof restored the original comparison
and solved it with the full context. An isolated left-left comparison
including the actual recursive call charge and progress as a binder
also passed.

## Local progress and migration

Replacing the isolated left-left progress binder with the actual local
`have progress` and its case proof reproduced the failure. The comparison
retained the unscaled inequality in the arithmetic context. The coordinator
updated the public solver to instantiate solved metavariables in local
declarations. With r56-mvars, that same isolated comparison and all three
negative controls passed. In scratch these controls used `fail_if_success
ram_bound` before introducing `layerRoom`, then dropped progress entirely,
then kept only the weaker inequality. The complete context closed the
original target.

The consumer drops both helper proofs and their applications. There is
no replacement adapter or per-case arithmetic hint. The author still
proves the representation and branch evidence, search progress and the
fixed allowance, supplies rotation and recursive contracts, and preserves
the independent work and depth arguments for the empty tree.

## Final validation

The complete migrated source with only scratch `#print axioms` queries
appended passed locked WSL `lean -j2` on the updated public path. There
were no residual comparisons or call premises. Each of `layerRoom`,
`splay_workDepth_at`, `splay_costBound_of_workDepth`,
`splay_depthBound_of_workDepth`, `splay_costBound_at` and
`splay_depthBound_at` reported only `propext`, `Classical.choice` and
`Quot.sound`. No source implementation, statement, settings or domain
changed. These conditional bounds still require separate realizability
and source correctness evidence.
