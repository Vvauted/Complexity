# R55. Inferring both prices for disjoint views

## Question and setup

Can the caller choose a pair of numbers before introducing any source
arguments, heap, postcondition or execution evidence? Use the published
traversal contracts in program order. Keep the two observations and
separation packed. Compare with the published prices only after synthesis.

## Two fixed mathematical arrays

The following shape worked in private WSL scratch with the traversal and
compiler namespaces open. The two underscores in the pair are inference
positions resolved by Lean during elaboration.

```lean
private def pairPrices (leftContents rightContents : Array Nat) :
    { p : Nat × Nat // FunctionWorkDepth program boundedMapPairId
      (fun args heap => args.head.Contents heap leftContents ∧
        args.tail.head.Contents heap rightContents ∧ args.head.Disjoint args.tail.head)
      (fun _ _ => p.1) (fun _ _ => p.2) } := ⟨(_, _), by
  ram_source_bounds_intro (xs ys limit)
  intro heap input
  ram_source_calls using [
    (boundedMap_workDepth leftContents, boundedMap_total_frame leftContents),
    (boundedMap_workDepth rightContents, boundedMap_total rightContents)]
  all_goals exact Nat.le_refl _⟩
```

The same proof also accepted `(_ + 2, _)`. Direct inference already
accounts for initialization. Neither a helper nor a launch witness was
needed. For both variants a separate `rfl` checked equality of the pair
with `(boundedMapPairBodyBound l.size r.size, boundedMapPairDepth.val)`
for arbitrary arrays `l` and `r`. The two prices are available together
with the cost and depth proofs on the original domain.

The author selects two contracts for the same function at different
array snapshots. The first source contract retains the returned unit,
the actual returned heap and a frame. Separation and the initial right
observation justify both second-call domains at that heap. No intermediate
value occurs in either inferred price. A price depending on a fresh
result would need a separate uniform bound or a state-dependent rule.

## Only the two sizes fixed

For `l r : Nat`, put `∀ leftContents rightContents : Array Nat,` and
`leftContents.size = l → rightContents.size = r →` inside the subtype
predicate before `FunctionWorkDepth`. This chooses the two witnesses even
before the mathematical arrays. Both variants checked by `rfl` against
`(boundedMapPairBodyBound l r, boundedMapPairDepth.val)`.

1. The existing caller's approach works. Introduce the two arrays and
   equalities, specialize each `boundedMap_workDepth` locally and rewrite
   its size using the corresponding equality. Finish as above.
2. The shorter proof passes the original contracts directly. Rewrite the
   inferred work once, after the calls. Depth needs no size facts.

```lean
  intro leftContents rightContents hl hr
  ram_source_bounds_intro (xs ys limit)
  intro heap input
  ram_source_calls using [
    (boundedMap_workDepth leftContents, boundedMap_total_frame leftContents),
    (boundedMap_workDepth rightContents, boundedMap_total rightContents)]
  case budget =>
    simp only [hl, hr]
    exact Nat.le_refl _
  exact Nat.le_refl _
```

This is the useful distinction from the existing cost-only caller.
The final comparisons permit normalization before assigning the outer
numbers. A convenience interface should allow that step when mathematical
parameters are quantified inside the domain. For an already published
pair cost, the direct uniform-depth application in R52 still suffices.

## Failure and validation

With both entry observations retained, clearing separation left
`h.body.resourceInput` followed by `h.body.input`. Both required
`ys.Contents finish rightContents` at the first returned heap despite
the available `xs.PreservesOutside heap finish`. Reflexivity resolved
the two numeric comparisons but could not complete the package.
Wrapping a local `let` containing the entire package in `fail_if_success`
gave a misleading success followed by delayed elaboration errors.
The final control runs inside the subtype proof after introducing the
packed premise. It clears separation in a temporary branch, runs both
calls, tries reflexivity and requires `all_goals done` to fail. The
intact branch then proves the package.

Checked in `~/complexity-loop-night/agents/r55-views` using the pinned
public WSL modules, `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-second.lock" lean -j2 TraversalPairPrices.lean`.
The final run passed without warnings. `#print axioms` for `pairPrices`,
`pairWithInit`, `pairPricesBySize` and `pairBySize` reported only
`propext`, `Classical.choice` and `Quot.sound`. All definitions and
controls stayed in scratch.

## Published CallBudget interface

Added one anonymous equality check to `Examples/Language/TraversalDepth.lean`.
It imports `TraversalCompositionCompiled`, which already imports
`TraversalCompiled` and has no dependency on `TraversalDepth`. The
existing pair cost and uniform depth are used only on the right of the
equality. The left uses `function_budget%` with the generated
`Implementation.boundedMapPair_onArgs`, the same two ordered certificates
and the packed conjunction of both observations and separation. No
embedding is needed within this table. The entry overhead, intermediate
heap, frame transfer and both comparisons require no client steps. The
check adds no public theorem, private adapter or alternate program.

A scratch check applied the inferred budget's `.property` directly at
the original environment-based domain of `boundedMapPair_costBound`,
with its exact price and depth 2. Thus both projections require separation
on the same domain. The independent uniform depth fact remains available.
The caller still chooses the mathematical arrays, disjointness predicate,
resource instances and the first source frame. Correctness and realization
remain separate.

Four isolated changes to the macro expression failed during synthesis,
without an expected price or an equality check. Removing
`∧ xs.Disjoint ys` or replacing the first `boundedMap_total_frame` by
`boundedMap_total` each left two right-content obligations. Changing
only the second resource or only its specification to the left array
each left one obligation for left contents on the right view.
The tested macro reported a type mismatch between `Nat.le_refl` and
`arg✝¹.Contents heap✝ right` (or `left` in the last two controls).
The numeric fallback obscures the missing observation. Restricting it to
comparisons would improve the diagnostic. No caller workaround was added.

Rechecked a fresh copy of the final file with scratch diagnostics under
the same slot 2 lock using `lean -j2 Examples/Language/TraversalDepth.lean`.
The anonymous equality reduced by `rfl`. The run succeeded without warnings.
`#print axioms` on the scratch-named equality `pair_prices`, the direct
property check `pair_on_disjoint_views`, `boundedMap_workDepth` and
`boundedMapPair_costBound` showed only `propext`, `Classical.choice`
and `Quot.sound`.
