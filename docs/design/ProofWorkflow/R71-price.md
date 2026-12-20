# R71 splay pricing

## Early status

Ready for shared build. All four recursive cases in
`Examples/Language/SplayWorkDepth.lean` now use the shared turn
theorems and `SearchDescent.progress`. Both comparison hypotheses and
the original grandchild arguments are preserved. The theorem statements,
R69 layer equation, R70 named budgets and proof limits are unchanged.
At handoff, slot 1 verification awaited the published Search module.

## Verification

After `r71-search` completed successfully, one locked WSL `lean -j2`
check of the migrated file passed without warnings in private slot 1.
The scratch-only `#print axioms` queries for `splay_workDepth_at`,
`splay_costBound_of_workDepth`, `splay_depthBound_of_workDepth`,
`splay_costBound_at` and `splay_depthBound_at` each reported only
`propext`, `Classical.choice` and `Quot.sound`.
