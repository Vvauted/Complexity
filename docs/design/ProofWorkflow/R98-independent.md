# R98 · Two allocating calls on a shared list tail

## Latest bounded price check

**No publication blocker. Automatic price comparison still leaves a goal.** The complete chapter goes directly through `arena_measure +calls` with named `prependPairBodySteps` and the existing `all_goals rfl`. It uses neither `ArenaReturns.mono` nor a price hint. The original inline `(show cursor + 3 ≤ limit by omega)` also passed. On a separate copy I restricted reflexivity to `case input.left` and `case tail.input.left`. That left exactly

```lean
case budget
⊢ callCost Source.program Source.prependId (prependBodySteps + 2) +
      (callCost Source.program Source.prependId (prependBodySteps + 2) +
        (2 * fieldCount Source.signatures[Source.prependPairId].result + 2)) ≤
    prependPairBodySteps
```

The single unfold in `MeasureTactic.samePrice` exposes `prependPairCost.val` behind `prependPairBodySteps`. The inferred expression is definitionally equal, as checked by the chapter's independent `rfl` equation. With this bounded comparison the final `all_goals rfl` is doing price work as well as closing the two representation leaves. No failed declaration was used as evidence.

The complete updated Windows chapter and both inline probes passed together, including the reverse order of the offered pairs. The six declarations checked by `#print axioms` were `prependMeasured`, `pairMeasured`, `prependPair_correct`, `prependPair_execute`, `inlineRoom` and `inlineReversed`. Each listed only `propext`, `Classical.choice` and `Quot.sound`.

On this same build six unguarded controls failed for the intended reasons. The old heap and cursor were rejected on `callHeap✝`, the wrong width at the first entry, and space for only one node left `cursor + 3 + 3 ≤ limit`. Depth 1 left `1 + 1 ≤ 1` at both calls. A bound of `prependPairBodySteps - 2` left the charge above against that reduced price. These runs used the pinned workspace under exclusive slot 2 with `LEAN_NUM_THREADS=1 lake env lean -j2`. No timeouts or auxiliary constant errors occurred.

## Plan from the public interfaces

Use [NativeConstruction.prependPair](../../../Examples/Language/LinkedList.lean) and the existing [constructor measurements](../../../Examples/Language/LinkedListAllocation.lean). The caller and both calls to `prepend` belong to `NativeConstruction.Source.program`. The imported cons primitive stays inside the already proved helper. The supplied pair list needs no import embedding.

The source constructs the inner node with `second` and then the outer node with `first`. Start with an arbitrary representation of `values` at `tail` in h. First try `NativeConstruction.prepend_refines (second, values) trivial` and `NativeConstruction.prepend_refines (first, second :: values) trivial` directly as the two total specifications. The second call must receive the first returned root at the first returned heap. The generated representation is the observation to test. The second input cannot be justified by the original tail observation alone. Keep `prependPair_correct` independent of resources.

## Measurement and author obligations

The public `prepend_ready_cost` gives an actual execution, readiness at depth 1 from c to `c + 3`, and `ArenaExecutionCost` at `prependBodySteps`. Its conclusion is an existential package. Project this once into the `ArenaReturns` shape required by the driver and show the whole conversion in the chapter. No new allocation proof, repeated source contract, or hand-written instruction count is needed.

At the outer entry supply positive width, both head ranges, the list representation and `cursor + 6 ≤ limit`. The initial option tag is covered by `ValueFits.option_node` from positivity. Check whether the driver needs that lemma explicitly. The second call needs space from `cursor + 3` and the first result's range. Target the generated `prependPairId` body at depth 2, ending at `cursor + 6` with the existing `prependPairBodySteps`. Check the inferred price against that public definition including both initialization charges and the caller return. Leave the stronger exact machine theorem `prependPair_execute` intact. The proposed chapter proves a core upper bound.

The existing exact proof separately establishes both room inequalities, names `heap.cons second tail`, instantiates the two execution packages at the two roots and heaps, then orders the two costs. Check which of these facts the new driver genuinely propagates. Record any remaining representation normalization or proof packaging explicitly.

## Planned refusal checks

Pin the second measurement to the original cursor or an unrelated heap. Try the wrong list input or reversed heads on arbitrary values, another callee, an incompatible width, missing initial representation or head range, space for only one node, insufficient depth, a smaller price and an omitted measurement. Inspect unguarded diagnostics before retaining controls. Keep only informative failures. No timeouts count as evidence.

This stage is a source review. No Lean file was written or checked. The driver and availability of the pinned example imports remain to be tested.

## First public MeasureCalls check

The pinned `Examples.Language.LinkedListAllocation` import was available. The complete measurement conversion uses `obtain ⟨run, ready, cost⟩ := prepend_ready_cost head tail heap positive fits room` followed by `exact ⟨_, _, _, _, run, ready, cost, _, rfl, rfl, le_rfl⟩`. This passed. With `observed : (Representation.list .nat).Rel values tail heap`, `positive : 0 < w`, the two head ranges and `room : cursor + 6 ≤ limit`, the direct attempt was

```lean
  arena_measure +calls
    [(prependMeasured, prepend_refines (second, values) trivial),
     (prependMeasured, prepend_refines (first, second :: values) trivial)]
```

The first call to `Source.prependId` at the original heap reported `no pair`. The correct `(second, values)` candidate reported `No goals to be solved`. The other candidate correctly failed on `(Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel (first, second :: values).1 second heap`.

Removing only positive width changed the correct candidate's failure to `could not establish this part of the measured call premise` with goal `0 < w`. Supplying the fully determined first measurement as a local proof reached the second call on `callHeap✝` and the matching `(first, second :: values)` pair again reported `No goals to be solved`. The first build passed `Tactic.normalizeValues` as preparation to `SourceInput.closeWith`. Its final `try assumption` can close a premise before the unconditional `unpack` and `discharge`. I reported this to the coordinator. A separate inline diagnostic using `show … by omega` as part of an offer also reported an unknown metavariable. The named proof isolated that issue. Neither form is needed for the proposed public proof.

## Independent checks

Two manual `ArenaReturns.call` applications closed the exact original body goal. Raw `refine` with an unassigned price first failed to infer `tailBound`. Giving the compiled suffix expression made the proof check. Each call uses `callCost Source.program Source.prependId (prependBodySteps + 2)`, then the caller returns `2 * fieldCount (.option (.node .nat)) + 2`. The nested sum matches `prependPairBodySteps` by conversion. The input proofs are `⟨rfl, observed⟩` and `⟨rfl, relation⟩`, where relation is the generated postcondition at the returned root and heap. No disjointness, guessed heap or copy of the list is involved. The older `arena_call` interface left two reflexive numeric representation leaves and `ValueFits w tail` after explicit room proofs. The latter follows from `ValueFits.option_node positive tail`.

The manual check and all probes used isolated WSL scratch under exclusive slot 2 with `LEAN_NUM_THREADS=1 lake env lean -j2`. The successful manual file printed only `propext`, `Classical.choice` and `Quot.sound` for the conversion, pair proof, `prependPair_correct` and `prependPair_execute`.

Seven unguarded entry checks reached the expected rejection. Removing the original list observation left `(ArgumentRepresentation.single (Representation.list CellTy.nat)).Rel (second, values).2 (Env.cons tail Env.empty) heap`. The caller's own specification was rejected as another callee. A source contract in the measurement slot was rejected as lacking a measured return. An unrelated heap, an early advance of the cursor, and a different width each failed the measurement entry check. Offering only the outer node contract failed the head comparison. Later handoff, room, depth and price checks require the matching call path to work.

## Corrected input normalization and projection build

The corrected input solver selected both unspecialized measurements. Before supplying the initial tag the remaining mechanical goals were `ValueFits w tail`, two reflexive `Representation.ofEmbedding (Function.Embedding.refl ℕ)` head relations and the comparison with `prependPairBodySteps`. The head relations reappear after selection has already checked the inputs. Using `[ValueFits.option_node positive tail]` and `all_goals rfl` suffices. An additional `exact Nat.le_refl _` alternative was unreachable and was removed.

The updated projection build passed the same full proof with no warnings. The chapter uses the generated refinements and one explicit conversion of the existing exact constructor cost. The author supplies the abstract list at each source call, the initial representation, positivity, both head ranges and the combined room bound. The driver infers the actual returned root, heap, cursor, second root range, both room inequalities and compiled charges. No source equation, representation adapter or instruction count is recreated. An independent equality checks the expanded price against `prependPairBodySteps` by `rfl`. This is an upper bound for the existing generated body. The exact machine result and independent source theorem remain unchanged.

The seven entry checks above still failed for their original reasons. At the second call the new diagnostics name `callHeap✝` directly. Pinning its measurement to the initial heap or cursor failed the measurement match. Both cases are retained in the chapter. Passing the original mathematical tail instead of `second :: values` left the required representation at `(Env.cons callResult✝ Env.empty) callHeap✝`. Offering room for one node left `cursor + 3 + 3 ≤ limit`. Removing the outer head range left `first < 2 ^ w`. At depth 1 the two residual depth goals were both `1 + 1 ≤ 1`. Lowering the bound by two left just the inferred two-call sum with the return charge `≤ prependPairBodySteps - 2`. No heartbeat failure was used.

### Additional diagnostic for inline proof terms

The ordinary family in the published chapter works. On the projection build, replacing its first measurement with the following fully specialized term still failed at the inline proof.

```lean
prependMeasured (heap := heap) (tail := tail) (head := second) positive secondFits
  (show cursor + 3 ≤ limit by omega)
```

The error was `unknown metavariable` with identifier `?_uniq.60263`. A separate successful file supplied `have enough : cursor + 3 ≤ limit := by omega` and passed `enough` in that position. Binding the full measurement as a local proof also passed. Neither adaptation is used in the chapter. The coordinator received this diagnostic.

## Final chapter check

I copied the complete Windows [MeasuredCalls chapter](../../ComplexityDocs/Verification/MeasuredCalls.lean) into the isolated WSL directory and appended only the axiom checks. Under the exclusive slot 2 lock, `LEAN_NUM_THREADS=1 lake env lean -j2` exited successfully without warnings. The conversion `prependMeasured`, the driver proof `pairMeasured`, `prependPair_correct` and `prependPair_execute` each printed only `propext`, `Classical.choice` and `Quot.sound`. No shared build or manual registration was performed.

## Automatic initial tag and price comparison

I retried the same chapter after removing all three `using [ValueFits.option_node positive tail]` clauses and the concluding `all_goals rfl`. The driver solved the optional node range and the comparison with `prependPairBodySteps`. The only remaining targets were

```lean
⊢ (Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel (second, values).1
    (Env.cons second (Env.cons tail Env.empty)).head heap

⊢ (Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel (first, second :: values).1
    (Env.cons first (Env.cons callResult✝ Env.empty)).head callHeap✝
```

At this point `MeasureCalls.remainingInput` tested the syntactic head `Eq`. These targets have head `Representation.Rel`. Its `ofEmbedding` definition reduces the relation to equality. I reported this distinction to the coordinator. The tag-free version with `all_goals rfl` passed under the same slot 2 lock. The four axiom checks remained clean. The separate price equation verifies the actual call and return formula independently.

The tag-free public chapter passed in full. Separate unguarded checks still reached the second call on `callHeap✝` and rejected both the old heap and the old cursor as mismatched measurements.

## Public constructor measurement and inline proof retry

For the bridge consumer, `ComplexityDocs.Verification.MeasuredCalls.prependMeasured` is now public with the original name and type. A fully qualified `#check` confirmed implicit w, limit, cursor, heap, tail and head followed by positivity, head fit and room. It returns depth 1, cursor advance by 3 and `prependBodySteps`.

The subsequent elaboration build **resolved the inline proof failure**. I repeated the same first candidate with `(show cursor + 3 ≤ limit by omega)` directly inside the pair. The second measurement stayed unspecialized. The entire two-call proof passed with the original `prependPairBodySteps`, depth 2 and `cursor + 6`. No local name for the room proof or the first measurement was needed.

The final Windows chapter plus scratch-only checks passed without warnings under exclusive slot 2. Fully qualified axiom checks for the public `prependMeasured`, `pairMeasured`, `prependPair_correct`, `prependPair_execute` and the private-directory test `inlineRoom` all reported only `propext`, `Classical.choice` and `Quot.sound`.
