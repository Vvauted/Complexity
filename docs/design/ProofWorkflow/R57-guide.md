# R57 source replay guide

## Choice and evidence

Use a sibling manual page so the checked example imports only the replay
interface and the existing SegmentBeats source proof module. Reuse the
cut branch of `Beats.chmin`. No program, resource model, proof adapter or
registration is added. The helper's existing `Lower.eval` theorem supplies
the result and actual heap after both stores. The local `cut` equality
chooses the branch once `route_eval` rewrites the dispatch result.

The hint `reads` is a conjunction with two immediate proof fields. The
explicitly supplied `update.eval` is needed because a `Lower` witness
alone does not provide a simplifier equation. The hint list adds selected
facts to the automatic observations. It does not exclude other eligible
local comparisons or outcome equations. A small context of direct effect
equalities is also well served by an ordinary goal-only
`rw [f_eq]` and `simp [source_eval, *]`. Explicit simp arguments are useful
for tighter control over unrelated local equalities.

## Checks

Use the shared pinned WSL path, first exclusive build lock,
`LEAN_NUM_THREADS=1` and
`lean -j2 -R docs docs/ComplexityDocs/Verification/SourceReplay.lean`.
The initial scratch check also repeated the `Lower.eval` goal from its
constructor's actual three reads and two ordered writes. After supplying
the local subtraction identity, plain `source_replay Beats.lower_eq`
closed it. No recursive unfolding or resource premise was needed.

In the cut proof, selecting just the read pair failed as expected.
Generalizing the helper's initial heap to a different variable in scratch
also prevented replay, even with its equation supplied. Substitution
restored the positive result. With otherwise sufficient facts, adding
`Nat.le_refl _` was rejected. An isolated failing check confirmed the
diagnostic `observation has unresolved holes`. The checked page retains
the missing-helper and open-parameter controls.

The final standalone page check exited 0 without warnings. Scratch-only
`#print axioms ComplexityDocs.Verification.SourceReplay.replayCut`
reported `[propext, Classical.choice, Quot.sound]`. No issue with either
replay form was observed. Manual registration and aggregate builds remain
with the coordinator.
