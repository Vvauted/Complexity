# R72. Right-left descent diagnostic

## Scope

The selected case was the right-left branch of the R70 named-budget
splay proof. The scratch theorem specialized the parent to
`.node root other (.node child x y)` with `key root < query` and
`query < key child`. Its only recursive premise was the original paired
bound for `x`. It retained the progress proof by cases on `x`, the
representation observations at the actual entry heap, the layer
inequalities and both named rotation certificates. It used the R70
scratch projection of `budget.property` and the original proof limits.
The profiler options were scoped to this branch theorem.

## Incomplete run

One isolated WSL slot 2 invocation used the pinned public path and
`lean -j2 RightLeft.lean` with `profiler` and `trace.profiler`.
An initial exact process-name check missed the toolchain's absolute
executable path. The parent lock command, child arguments and private
working directory subsequently identified the active Lean process.
At the coordinator's cutoff it received SIGINT after 291 seconds of
process lifetime, excluding lock wait. The command exited and released
the lock. No further diagnostics were started.

The private trace file was empty. No branch acceptance result or axiom
report was obtained in this run. The previously checked full R70 proof
establishes the named-budget application but provides no phase profile.

## Limits of the evidence

The paired driver invokes the work and depth traversals separately
before sharing compatible obligations. Candidate selection is supplied
to each traversal. This identifies potential instrumentation points
only. The interrupted check does not distinguish candidate selection,
normalization, simplification, arithmetic, proof reconstruction, kernel
checking or profiler overhead. There is no basis here for a caching or
driver change. No public Lean file or shared build was changed.
