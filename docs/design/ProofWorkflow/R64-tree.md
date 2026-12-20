# R64 splay candidate selection

## Assessment design

In isolated slot 1 scratch use the R60 consumer with its own evidence
selection, allowances, progress and limits. Start with root hit, left
child hit and left-left descent. Compare a typed local lookup, its
elaboration inside the candidate list and the existing induction name.
For competing domains use the actual empty-tree cost and depth theorems
at the same function and program. The coordinator owns generic selection.
The initial assessment changed only this note.

## Isolated results

The no-call branch accepted the helper list with an inline typed lookup.
For the recursive branch the following term directly in the list failed
to unify the structural cost rule at the recursive call.

```lean
‹FunctionWorkDepth Implementation.program Implementation.splayId _ _ _›
```

Binding it first with `have picked := …` worked with the unique induction
hypothesis. The child-hit case also accepted the list
`[rightPair, leftPair, recursive]` without a local named `recursive`.
Reversing the order to `[recursive, rightPair, leftPair]` on this same
child hit also passed. The cost pass tries another candidate on failure.
The missing name is therefore tolerated even before a matching helper.
This behavior can mask a misspelling on a path that never needs that
certificate. A `first` fallback from a typed lookup to helper-only
selection passed in that isolated branch with unused and unreachable
tactic warnings for the first alternative.

## Full shared selection

One full scratch check replaced the per-branch selection tail with these
lines inside the existing nonempty `all_goals` block, after substitution.

```lean
ram_source_bounds using [rightPair, leftPair, recursive] simp [splayDepthBound, Tree.height]
all_goals ram_call_input
```

This worked without a new command. All four real progress proofs retained
their existing local name `recursive` for the induction hypothesis.
Empty-tree work and depth still used their original theorems. No private
adapter, additional assumption or change to resource formulas was needed.
The shared proof relies on the name being available on every recursive
path. A clearer alternative is separate groups for the helper-only and
recursive paths when avoiding an unbound identifier matters.

## Competing candidates

The isolated left-left step rejected the helper-only list. A valid pair
formed from `splay_nil_costBound` and `splay_nil_depthBound` shares the
callee identity but requires a nil tree. With this pair before the
recursive hypothesis, the checked chain could not finish. Reversing
these two candidates passed. Adding the nil pair as a later local
hypothesis also changed the typed lookup. The direct unguarded probe
reported the exact missing premise `value = BufferTree.root Tree.nil`
at `ram_call_input`. The earlier guarded version had checked failure
of the entire step including that input. This is a domain-selection
problem even with genuine proved prices.

For this consumer, standard selection already eliminates the repeated
lists. The remaining reason for an opt-in tool is to avoid dependence
on a common local name and context order. Consider only determined
paired certificates for the actual function and program. Preserve a
single choice for both projections and check the actual input domain.
Leave unresolved or competing domains visible for explicit selection.
Do not infer progress or select by price.

## Validation

All checks used isolated slot 1 WSL scratch and serial locked `lean -j2`
on the pinned public path. The successful isolated root hit, child hit,
recursive lookup and competing-candidate control proofs reported only
`propext`, `Classical.choice` and `Quot.sound`. The full scratch proof
passed without warnings. `#print axioms` on `layerRoom`, the paired
theorem, both projection lemmas and both published bounds reported the
same standard axioms. Failed probes were excluded. This initial check
left the Windows source and shared build unchanged.

## Public LocalBounds checks

The isolated left-left branch retained its specialized recursive
hypothesis, its actual progress proof and the original R60 observations.
With the public `LocalBounds` import the shared step succeeded even when
the later local nil certificate was still present. This is the same
competition that sent ordinary typed lookup to the wrong domain.

* Clearing the recursive hypothesis before adding any nil proof made
  the structural step fail with only the two rotation helpers.
* With only the nil proof at the recursive function, requiring completion
  with `done` failed. A single matching function index cannot supply
  an unproved domain.
* In scratch, `recursive.mono_bound` yielded another valid paired
  certificate on the same domain with one extra unit of work. The step
  itself failed under `fail_if_success` while both were available.
  Removing that extra choice let the correct recursive proof and
  competing nil proof coexist and the step closed.

The isolated theorem passed a locked check without warnings.
`#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound`. No diagnostic certificate is part of the consumer.

## Migration

In `Examples/Language/SplayWorkDepth.lean` all nonempty branches now
finish together after the original argument substitutions.

```lean
ram_source_bounds +local using [rightPair, leftPair] simp [splayDepthBound, Tree.height]
```

The local hypothesis name need not occur in the list. There is no
separate call-input pass or per-branch candidate list. The four
algorithmic progress proofs, empty case, representation selection,
rotation comparisons and layer allowance remain. All public theorems,
domains, prices, depth expressions and proof limits are unchanged.
No private adapter was added.

The migrated file with only axiom queries appended in slot 1 scratch
passed locked WSL `lean -j2` on the pinned public path without warnings.
`layerRoom`, `splay_workDepth_at`, `splay_costBound_of_workDepth`,
`splay_depthBound_of_workDepth`, `splay_costBound_at` and
`splay_depthBound_at` each reported only `propext`, `Classical.choice`
and `Quot.sound`.
