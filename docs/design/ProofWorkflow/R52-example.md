# R52. Work and internal depth for two in-place traversals

## Design and decision

Check the existing pair on its original domain. The entry heap carries
the left and right contents and the two views are disjoint. Require exactly
`boundedMapPairBodyBound leftContents.size rightContents.size` and internal
depth 2. Both scratch proofs established this same `FunctionWorkDepth`.
Given the published pair cost and uniform nesting, one application suffices.

```lean
FunctionWorkDepth.of_uniform_depth (boundedMapPair_costBound leftContents rightContents)
  boundedMapPairDepth.property
```

The cost proof already handles the intermediate frame. Uniform depth holds
for realized returns regardless of contents. This application restricts it
to the cost domain. It does not test whether the paired driver propagates
a postcondition. Keep the second proof in scratch to test that behavior.
There is no additional public traversal theorem or private library adapter.

## Independent check of the chain

With the traversal namespace and `Ram.LanguageCompiler` open, the following
proof closed the exact claim with no remaining goals.

```lean
  ram_source_bounds_intro (xs ys limit)
  intro heap input
  ram_source_calls using [
    (boundedMap_workDepth leftContents, boundedMap_total_frame leftContents),
    (boundedMap_workDepth rightContents, boundedMap_total rightContents)]
```

The caller supplies the ordered contracts and keeps `input` packed.
The first continuation receives the actual unit result, a fresh heap
`finish` and the mapped left observation paired with
`xs.PreservesOutside heap finish`. Its locals still contain the original
views and limit. Both second-call domains need
`ys.Contents finish rightContents`. Separation and the entry observation
permit that transfer even for slices of the same object. The final return
needs no additional frame. Neither proof infers termination, word safety or
realizability from these prices.

For sizes `l` and `r`, write `C n` for
`callCost program boundedMapId (boundedMapBodyBound n)` and `W l r` for
`C l + 2 + (C r + 2 + (2 * fieldCount .unit + 2))`.
Lean checked by `rfl` that the published body bound at the two array
sizes equals `W l r + 2`. Each discarded call has its sequence charge,
the return uses the actual field count and initialization is added once.
The two sequential calls reuse capacity, giving
`max (1 + 1) (max (1 + 1) 0)`.

## Negative controls

Each row changes one input to the proof. The table lists open goals in
driver order, before any manual repair.

| Change | Result |
| --- | --- |
| Clear separation, clear the right observation, or use plain `boundedMap_total` for the first call, tested separately | `h.body.resourceInput`, then `h.body.input`, both `ys.Contents finish rightContents` |
| Instantiate only the second source contract with the left array | Only `h.body.input`, asking for `ys.Contents finish leftContents` |
| Instantiate both second contracts with the left array | `h.body.resourceInput` and `h.body.input` for that wrong observation, then `budget` requiring `W l l ≤ W l r` |
| Use the pair source theorem for the second traversal | Structural application fails. The selected function requires `FunctionTotal program boundedMapId` |
| Supply only the first pair | `h.body.cost` for the second call and return, `h.body.depth.head` for the second call, an unnamed `Nat`, `budget`, then `capacity` with undetermined continuation prices |
| Request one fewer instruction with `(W l r - 1) + 2` | Only `budget`, requiring `W l r ≤ W l r - 1` |
| Request internal depth 1 | Only `capacity`, requiring `max (1 + 1) (max (1 + 1) 0) ≤ 1` |

The incomplete list is safely rejected at proof completion. A diagnostic
naming the unpriced call would be clearer than the bare numeric goal.
These failures describe the supplied certificates and proof attempts.
They do not establish lower bounds on all executions.

## Validation

Before publication the exploratory proof took uniform traversal depth as
an explicit premise. A local `have` hid the inferred subtype value.
Using `let` retained the projection and checked depth 2. The final proofs
instead use the published `TraversalDepth`, `TraversalCompositionCompiled`
and `CallInputs` modules. The selected functions belong to the same program,
so no import embedding is involved.

Inspected the actual errors from each failing variant, then replayed all
nine under `fail_if_success` in the isolated WSL file
`~/complexity-loop-night/agents/r52-example/TraversalPairBounds.lean`.
The wrong-function check stops at application. Other checks require
`all_goals done` to reject the remaining premises. The final
`flock "$HOME/.complexity-loop-second.lock" lean -j2 TraversalPairBounds.lean`
used the pinned public lake environment and `LEAN_NUM_THREADS=1`.
It exited successfully without warnings. `#print axioms` for both private
scratch theorems, `boundedMapPair_of_uniform_depth` and
`boundedMapPair_workDepth`, listed only `propext`, `Classical.choice`
and `Quot.sound`.
