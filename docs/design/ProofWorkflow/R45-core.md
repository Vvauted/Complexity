# R45 generic heap change

## Baseline

Windows HEAD was `7146672`. The supplied pinned WSL tree had no Git metadata.
Before publication, the isolated `~/complexity-loop-night/agents/r45-core`
retained `Baseline.lean`, `Direct.lean` and their matching logs. The first
probe used an invalid product spelling and failed elaboration. With
`Prod Nat Nat`, the direct proof passed against `Heap.Frame` alone.
`#print axioms PreservesOutside.trans` reported `propext` and `Quot.sound`.

The direct author proof took the final representation, two observation
equalities and two frames. It composed the equalities, transported the
second frame to the first footprint, composed the frames and transported
a supplied predicate. This already fit in one tuple without private helpers.

## Adaptation

The R45 priorities remain 25/25/20/15/10/5. This part covers frames and
evidence reuse at call boundaries. Given two changes, the caller writes
`a.trans b` and can use `(a.trans b).preserve P h`. The three public proofs
each use one direct term. There are no private helpers, instances or
consumer adapters. The second frame is transported using the first
observation equality. Both intermediate indices must agree.

Each producer still supplies all three fields, including representation
at the intermediate heap for the first change. The direct composite
alone did not need that intermediate proof. Packaging pays off when
the producer already establishes it and callers reuse the result.

## Validation and limits

WSL used the supplied public Lake path, `LEAN_NUM_THREADS=1` and one
`flock "$HOME/.complexity-loop-build.lock" lean -j2` invocation at a time.
The unchanged scratch copy of the module passed alone (`Module.log`).
The first appended checks passed with two unused-variable warnings
for hypotheses used only in rejected terms (`Checked.log`). Prefixing
those binders with underscores gave a clean run (`Final.lean`, `Final.log`).

Anonymous examples checked reflexivity, field notation for composition
and predicate transport. Five `fail_if_success` checks rejected a different
intermediate heap, a different intermediate model, a frame ending too
early, reflexivity for unrelated observations and representation at the
wrong endpoint. The matching composition closed the same goal.
`#print axioms` for `Change.refl`, `Change.trans` and `Change.preserve`
reported only `propext` and `Quot.sound` for each.

Clients still prove the initial representation when needed, actual
writes, separation and any properties beyond the observation. Execution,
termination and resource bounds remain independent. Tree and array
specializations, caller savings and shared builds require separate checks.
