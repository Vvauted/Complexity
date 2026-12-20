# R67 selecting a splay grandchild

## Decision

Ordinary Lean suffices for this two-level descent. The shortest checked
replacement inside the left-left comparison names only the chosen tree.

```lean
have ih : motive x := by
  solve_by_elim only [below, PProd.fst, PProd.snd]
clear below
branch_case leftLeft
```

Use `c` for left-right and right-left, and `x` for right-right with the
original binders. The proof keeps the existing comparisons, branch labels
and empty-tree coverage. The restrictive `only` matters. Plain assumption
could not see through the original evidence. No hidden adapter is needed.

## Evidence shape

The probes used the actual `Tree.brecOn` in a scratch copy of
`Examples/Language/Splay/Descent.lean`. Its step takes
`(t : Tree Nat) → Tree.below (motive := motive) t → motive t` here,
with `motive : Tree Nat → Prop`. In the left-left branch the local
head was `Tree.below (Tree.node z (Tree.node y x c) b)`.
The original selected type printed as `(fun t => motive t) x`.

`#print Tree.below` showed a reducible definition via `Tree.rec`.
Writing `B t` for the below type and `M` for its motive, the nil case
reduces to `PUnit` and the node case to

```lean
PProd (PProd (M a) (B a)) (PProd (M b) (B b))
```

In particular, the pair head is `PProd`, even for this Prop-valued
motive. Reduction stops at an unknown subtree. The projections are
`PProd.fst` and `PProd.snd`. A selector limited to conjunctions or
ordinary products would miss this example.

## Decomposition alternatives

The same restricted search also worked after `clear * - below` inside
the local proof. A third known node along the left spine defeated the
default projection search. The following ordinary alternative worked
at that depth and at every original recursive leaf, without adjusting
settings.

```lean
have ih : motive x := by
  clear * - below
  dsimp only [Tree.below] at below
  casesm* PProd _ _
  exact ‹motive x›
clear below
branch_case leftLeft
```

Without reducing `Tree.below` first, `casesm*` reported no match.
Clearing locally keeps unrelated evidence out of the typed lookup
without removing branch parameters from the outer handler.

Joint decomposition before the child comparison also passed. On the
left use `rcases below with ⟨⟨-, ⟨⟨hx, -⟩, ⟨hc, -⟩⟩⟩, -⟩`. On the right
use `⟨-, ⟨-, ⟨⟨hc, -⟩, ⟨hx, -⟩⟩⟩⟩`. After the comparison, introduce
`have ih := ‹motive x›` or the corresponding proof for `c`, then
`clear hx hc`. Clear both without adding an induction hypothesis for
the child hit. This approach still requires the layout of both sides.

## Compatibility and controls

`branch_case` reverts every local after the motive in context order.
Keeping an early `hx` and clearing only its sibling moved `motive x`
before `query < key y`. Lean rejected equality with the original
eliminator because the handler type changed. Reintroducing the selected
proof after the guard restored the original order. The scratch file
checked each successful replacement against the original, for example

```lean
example : @splayInduction = @byType := rfl
```

Homogeneous equality requires the elimination types to agree by
definitional equality. The proofs themselves are proof irrelevant.
This checks type compatibility independently of the method of selecting
the hypothesis. The initial probe left public code unchanged. Source and resource
consumers were not rebuilt in this assessment.

Restricted search recovered both grandchildren in a separate conjunction.
It failed on the parent, an unrelated tree, another predicate at the right
tree and an unknown shape, even with a fallback proof of the requested
conclusion in context. An unspecified index in `have h : P _` failed
placeholder synthesis. Explicitly opening an existential witness and
trying the projection search on its dependent proof also failed.
A duplicate branch label was rejected by `#check_failure`. These checks
do not guarantee rejection of every open term by a generic proof search.

All checks used slot 1 scratch with the pinned public WSL path and the
shared exclusive lock for `lean -j2`. The final clean batch included
the original, restricted search, joint typed lookup, reduced decomposition,
third-level proof and the successful control theorems. All reported no
axiom dependencies under `#print axioms`. The initial inspection placed
a print command between a doc comment and its declaration. The corrected
probe separated the commands. Failed probes were excluded from validation.

## Remaining interface need

For this tree the main remaining costs are repeating a projection search
and clearing the original evidence before every handler. A shared selector
is worth considering if other recursive types also require representation
knowledge or deeper search. It could inspect only specified evidence,
reduce visible pair heads, require a determined application of the active
motive and place the selected premise after the guards. It should leave
the choice of subtree and comparisons to the author. Generic automation
and public integration remain with the coordinator.

## Migration and final check

The decision was to use ordinary Lean without adding a selector.
In `Examples/Language/Splay/Descent.lean` each recursive leaf now gives
`ih` the selected motive application and uses
`solve_by_elim only [below, PProd.fst, PProd.snd]`. The comparisons,
handler names and order, clearing of `below`, imports and proof limits
are unchanged.

The exact migrated file passed locked `lean -j2` in private WSL slot 1.
A second locked check appended the original positional proof under a
private name in scratch. Lean accepted
`@splayInduction = @originalDescent` by `rfl`. Both principles and the
equality theorem reported no axiom dependencies. The coordinator owns
downstream builds.
