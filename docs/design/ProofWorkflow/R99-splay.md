# Reuse the selected splay descent

## Matching a branch

[Descent](../../../Examples/Language/Splay/Descent.lean) gives a direct
induction hypothesis on exactly one original grandchild in each recursive
case. For a root `z`, selected child `y` and query `q`, the correspondence
in [Search](../../../Examples/Language/Splay/Search.lean) is

| Case | Parent | Guards | Recursive index |
| --- | --- | --- | --- |
| `leftLeft` | `node z (node y x c) b` | `q < key z`, `q < key y` | `x` |
| `leftRight` | `node z (node y x c) b` | `q < key z`, `key y < q` | `c` |
| `rightLeft` | `node z a (node y c x)` | `key z < q`, `q < key y` | `c` |
| `rightRight` | `node z a (node y c x)` | `key z < q`, `key y < q` | `x` |

The middle tree in `SearchDescent` is the immediate child. The final
tree is the index of the recursive hypothesis. Matching the parent
alone cannot distinguish the two turns under either selected child.
Even an empty grandchild has an induction hypothesis. In that case the
parent's search adds just one edge. `SearchDescent.progress` works in
both cases and is the inequality needed for the layer charge.

## Which facts can the clients use?

For [SplayWorkDepth](../../../Examples/Language/SplayWorkDepth.lean),
generate the relation and its progress projection at induction. Keep
the empty branch, compiler equation, represented reads, rotation bounds,
height arithmetic and recursive contract selection unchanged. The
explicit specialization of four search theorems should disappear.
The progress inequality is a mathematical input to the work comparison.
The internal call capacity still depends on tree height.

The [correctness induction](../../../Examples/Language/Splay/Correctness.lean)
generalizes the heap. It supplies each recursive handler with a
grandchild representation, inherited uniqueness, branch guards and
the resulting `AccessResult`. The actual uses of `SearchDescent` are
inside `zig_zig_left`, `zig_zag_left`, `zig_zag_right` and `zig_zig_right`
in [CorrectnessLeft](../../../Examples/Language/Splay/CorrectnessLeft.lean)
and [CorrectnessRight](../../../Examples/Language/Splay/CorrectnessRight.lean).
Each currently constructs that relation again from the two guards.
Changing just the outer induction would leave it unused.

A future shared proof could pass the relation alone into the handler
body in place of its local search theorem application. Preserve existing
handler signatures with wrappers if needed. Omit the progress projection
for that client. Both comparison guards remain useful for source replay.
The recursive result supplies `recTrace.eq_nil_iff`, which selects the
two alternatives in `step.focus` and `step.depth`. They identify the
correct focus and the single or double rotation count in the parent
certificate. The relation does not provide buffer representation,
disjointness, frame preservation, or the actual intermediate stores.

I checked this use in isolated WSL slot 1 with pinned imports and the
shared lock. For the left-left parent, the actual recursive certificate
ending in `.nil` gave `.zigLeft` after substitution. A certificate ending
in a node gave `.zigZigLeft recTrace`. Both proofs used the relation
directly without a work premise or progress projection. The private
`#print axioms` checks reported only `propext`, `Classical.choice` and
`Quot.sound`. No correctness module was changed.

## Driver checks planned

Use the four ordinary search theorems and `SearchDescent.progress`
with the proposed `branch_steps%` eliminator. Check the original case
labels and the whole paired proof with its published projections.
Probe an omitted transition, a transition valid only for the sibling,
an additional unavailable guard and the effect of omitting progress.
Distinguish elaboration failures from an open cost comparison.
Check the dependencies of the migrated theorem and projections.

## Migration and checks

The full paired proof passed on the first driver run. The sole new
import is `Complexity.Tactic.BranchSteps`. Applying `branch_steps%`
to `splayInduction key query` with the four search theorems and
`deriving [SearchDescent.progress]` replaces the manual specializations.
There is no new adapter. The common body still proves the actual
read, guard, call, work and depth obligations. The caller supplies
the transition families, their fixed parameters and the projection.
No pricing assumption enters the induction principle.

A private branch check named `leftLeft`, `leftRight`, `rightLeft` and
`rightRight` explicitly. Each original recursive hypothesis was followed
by the precise `SearchDescent` for the row above and its progress
inequality. Both explicit use of those binders and `ram_bound` on each
inequality passed. The application here has one direct recursive
hypothesis per recursive branch and a unary `Tree Nat → Prop` motive.
It does not test higher-order or mutually recursive hypotheses.

Three unguarded eliminator checks failed with
`no supplied transition relates … to this recursive child with the local guards`.

* Omitting `search_left_left` left no evidence from
  `Tree.node z (Tree.node y x c) b` to `x`.
* A valid but restricted version of that theorem also required
  `x ≠ .nil`. Both comparisons were available, but that premise was
  absent. The same edge was rejected.
* A private structural induction selected `c` under the left-left
  comparisons on that very parent. Its recursive hypothesis was valid
  by structural descent. The search transition to `c` was rejected.

Omitting the projection alone in the full example reached the default
recursion limit at `ram_source_bounds +local`. This is a diagnostic
limitation and does not count as a logical rejection. With unchanged
settings, the isolated left-left case retained the correct relation,
both comparisons and the hypothesis for `x`. Without the projection
`ram_bound` left exactly

```lean
searchDepth key query x + 1 ≤ searchDepth key query (Tree.node z (Tree.node y x c) b)
```

The relation proves this via `.progress`. The arithmetic tactic alone
does not apply the projection. The migrated proof passes it explicitly.

The Windows module matches the successful private copy excluding the
axiom queries. Locked WSL slot 1 used the pinned public imports,
`LEAN_NUM_THREADS=1`, `lean -j2` and the original source settings.
`#print axioms` for `splay_workDepth_at`, `splay_costBound_of_workDepth`,
`splay_depthBound_of_workDepth`, `splay_costBound_at` and
`splay_depthBound_at` reported only `propext`, `Classical.choice`
and `Quot.sound`. The isolated branch check reported only `propext`
and `Quot.sound`.
