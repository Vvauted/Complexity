# R72 independent recursive suffix profile

## Scope

One private WSL slot 2 invocation imported the pinned `Examples.Language.WorkDepth` and replayed the original `bounds` declaration under `Suffix`. Only `profiler` and `trace.profiler` were enabled locally after import. The proof retained the induction, actual read, `using [ih]`, `ram_call_input`, `core`, work initialization and depth. It passed. `#print axioms Suffix.bounds` reported only `propext`, `Classical.choice` and `Quot.sound`. The measurements exclude waiting for the lock and building dependencies.

## Where the sample spent time

The proof elaboration span was 29.76 s. The nonmatching cell case alone occupied 26.87 s, including 23.00 s under `ram_source_cost_step` and 3.81 s under `ram_source_depth_step`. The paired structural step took 26.81 s inside that case. There is no recursive call on this path. The matching case's explicit `ram_call_input` took 0.062 s. This proof uses an explicit hypothesis, so the profile says nothing about scanning competing local certificates.

The cumulative profiler reported 8.28 s in simplification and 1.42 s in type checking. The final kernel declaration check took 0.23 s, with auxiliary proofs checked separately. These are overlapping categories and nested spans. They cannot be added. A particularly long 9.80 s temporary compiler event sits inside elaboration of the `dsimp` configuration for `Value` and `CellValue`. Other occurrences of the same configuration have much shorter compiler events. A single wall-clock sample cannot attribute that entire delay to useful compiler work or predict a stable runtime.

## Repeated work and candidate changes

1. The miss evaluates two false guards. The trace shows four top-level `normalizeValues` tactic sequences in the work pass and four in depth. This matches `costBranch` and `depthBranch` trying true then false at each test. Both call `closeBranchGuard`. Each begins with `dsimp ... at *` and coordinate simplification across the context. `WorkDepthTactic.inferBounds` shares remaining goals only after these decisions have already been made.
2. One simplification descends through `Atom.nat 0 =?= Atom.nat 0` into the typed local environment and two reductions of `signatures[countId]`. The trace repeatedly displays that signature lookup, `Value τ`, and `Env.cons` projections. Identical printed heads alone do not establish identical local contexts.
3. First try preparing the fixed simplifier rules and configurations once per structural invocation, passing a fresh goal-local context to the simplifier. In particular avoid repeatedly elaborating the quoted `failIfUnchanged := false` configuration in `Tactic.normalizeValues`. Keep local hypotheses and dependent type reductions scoped to the current goal.
4. For ordinary Boolean branches, try normalizing the condition once to establish a checked polarity before applying the corresponding rule. A cheap target-only attempt can handle a concrete length test. The read-dependent test still needs aligned reads and the actual heap equation. Reuse across work and depth would require rechecking the guard proposition in the receiving context, including the entry state and all local dependencies. Fall back to the existing restored search and uniform rule on failure.

No tactic was changed. The earlier R69 controls on this same counter rejected removing the recursive certificate on a hit or the observed read on a miss. Those are useful controls for any future fast path. This single diagnostic added no new proof variant or negative run. It does not establish scaling on a larger caller.
