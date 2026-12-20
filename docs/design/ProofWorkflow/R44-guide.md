# R44 guide review

## Baseline

The coordinator identified the initial public WSL library as 7146672.
The shared build directory has no Git metadata. The isolated probe in
`~/complexity-loop-night/agents/r44-guide/Baseline.lean` uses only
`Complexity.Language.Heap.Automation`. Its two calls share the actual
intermediate heap. Given `ha : a ⊆ allowed` and `hb : b ⊆ allowed`,
the direct comparison is one line.

```lean
exact (first.mono ha).trans (second.mono hb)
```

The probe checks that the old closing tactic fails and prints the axioms
of the explicit proof. A separate diagnostic intentionally leaves the
result of `heap_frame_steps` open in scratch to record the precise goal.

The locked WSL run with `lean -j2 Baseline.lean` saved `Baseline.log`
before publication. The guarded failure passed. `#print axioms calls`
reported only `propext` and `Quot.sound`. The diagnostic returned exit
code 1 as expected. Even with both inclusions in context the entire
`Heap.PreservesOutside allowed start finish` goal remained.

## Guide design

The first example groups the same inclusions in a conjunction. The manual
proof would project both fields, widen each frame and compose them.
`heap_frame using [bounds]` asks the tactic to do all three operations.
The second example keeps one bound inside a quantified invariant and
checks the remaining obligation with `exact covers b hb`. There are no
private helpers, custom records or additional imports.

The caller still provides both physical effects, matching heaps and a
justification for each inclusion. Overlap between the two permitted sets
is allowed. No claim follows about preservation inside their union.

## Candidate validation

All runs used the ordinary pinned public `LEAN_PATH` from `lake env`,
`LEAN_NUM_THREADS=1` and one `flock "$HOME/.complexity-loop-build.lock" lean -j2`
invocation at a time in the isolated directory.

* `FrameAutomation.lean` matched the edited guide by `cmp` and passed
  unchanged with no diagnostics, including the older failure checks.
* `Guide.lean` also checked the two new proofs as named scratch copies.
  `#print axioms calls` and `#print axioms calls_of_cover` each reported
  only `propext` and `Quot.sound`.
* `Checks.lean` replayed the original two separate inclusions with just
  `heap_frame` and the same axiom dependencies. With the second bound
  removed, the closing tactic failed as required. The diagnostic checked
  the target with `guard_target` and deliberately left only `b ⊆ allowed`
  open (exit 1). The scratch rejection check also produced three unused
  variable warnings because its fallback uses no frame facts.

Both direct proofs take one line. The improvement is automatic selection
of the two inclusions and their composition at the shared heap, plus an
actionable missing premise. Deriving the call effects and the region
invariant remains the author's work.
