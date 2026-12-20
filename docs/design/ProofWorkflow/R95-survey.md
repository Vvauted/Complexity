# R95 · Changed cursors at fixed launches

## First consumer to check

Use [FreshReaderMeasured](../../../Examples/Language/FreshReaderMeasured.lean), in the declaring module because `sampleCharge` is private. The existing `sampleFootprint` instantiates a reservation for a program input. A separate fixed-launch check can reuse the same measurement for arbitrary preloaded heaps. It would be a new application of `ArenaReturns.execute`. The file currently proves a footprint bound.

Take a `FunctionArenaLaunch Reader.program Reader.sampleId d limit placement (Reader.sample_args n v) heap cursor entry`, `1 ≤ d` and `cursor + n ≤ limit`. The two fields of `launch.arguments` at `.here` and `.there .here` supply the length and initializer ranges at this w. Apply `(sampleCharge n).property` at that heap, cursor and limit, then `mono_depth` and `ArenaReturns.execute` with `sample_total` and its trivial input. Require one outcome satisfying all of

* `outcome.value = if n = 0 then 0 else v`
* `outcome.cursor = cursor + n`
* `outcome.result.steps ≤ Ram.LocalCompiler.Function.callSteps (programControl Reader.program) (lowerFunc Reader.program Reader.sampleId) (sampleSteps n + 2) + 1`

The contents used by the nonempty read belong to the constructor's returned heap. The measurement already proves their range using the replicate observation and the initializer range. Launch-time lookup on the original heap cannot replace that proof. Even at zero length the source contract supplies no heap equality. Keep arbitrary spare capacity and the exact returned cursor.

## Hard existing publication

[RepeatAppendReady.execute](../../../Examples/Language/ArrayIterationReady.lean) actually publishes a growing arena at depth 2. It projects count, rewrites chunk size by `chunkObserved.size_eq` to use the second argument range, builds an invariant, instantiates `function_measured` and independently instantiates `RepeatAppendCost.functionCost … .property` at the same arguments and heap. It uses `ArenaMeasured.execute_le` with `repeatAppend_copies` and `⟨rfl, chunkObserved, initialObserved⟩`. This is an important boundary for a common entry API.

* Reuse argument projections and, where a same-heap contents proof is available, derive element ranges through the launch heap representation. The initial payload needs its representation projected to expose those contents. Keep the existing range hypotheses in the published signature.
* The first remaining storage obligation is `cursor + reserve count initialValue.values.size chunkValues.size ≤ heapLimit`. Keep the mathematical bounds on `initialValue.copies + count` and `initialValue.values.size + count * chunkValues.size` explicit. Neither scalar fit nor the current cursor bound implies these.
* Preserve `heap.ShapeExtends outcome.heap` and the body-step inequality as well as the cursor, represented result and invocation bound. The smaller conclusion of `ArenaReturns.execute` omits shape and body steps. Retain `execute_le` here and keep `RepeatAppendCost.functionBodyBound` intact. Its initialization is already included.

## Interface and controls

Prefer theorem-level launch projections and the existing execution eliminators. A thin tactic can match a measured theorem and supply projections. Keep the resulting execution available to downstream proofs. [ScopeCompiled.make_runUntil](../../../Examples/Language/ScopeCompiled.lean) illustrates why. It uses `launch.execute_total` with readiness, retains only `cursor + 1` and bounds accesses by `workspaceWords cursor n`, including temporary storage and both ABI frames. Its space proof needs the actual invocation and `launch.arena.cursor_le`. [LinkedListAllocation.prependPair_execute](../../../Examples/Language/LinkedListAllocation.lean) instead needs exact counts via `execute_eq` and two successive three-word allocations. A common projection step transfers across these examples without changing their accounting.

For the reader check, accept exact fit and spare room. Refuse missing room, depth zero, a measurement at another width, heap or starting cursor, and a requested unchanged cursor for arbitrary n. Keep placement and machine input fixed by passing the original launch through unchanged. A larger auxiliary width, a substituted limit or a fresh launch would discard the actual code, stack, rooting and arena obligations. For repeat append, reject a stale contents observation and a missing growth bound. Do not infer storage from the number of returned words.

This is a public source review only. The proposed checks have not been run. No proof changes, builds or axiom checks were made.
