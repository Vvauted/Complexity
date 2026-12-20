# R69 fixed charges in the splay bound

## Design

Freeze the passing R64 consumer in private slot 1 scratch before the
separate rotation migration. The coordinator owns any library work.
Remove the private allowance proof and its local recursion option and
both rotation inequalities. Keep the real `leftLeft` progress and
precondition, the recursive bound, both helper certificates, observations
and original heartbeat limit. Compare ordinary unfolding on the goal
with an equation that keeps the layer available for scaling. Use only
the existing compiler's static size expression for the fixed allowance.
No assumption about execution time follows from static size alone.

All checks use locked WSL `lean -j2` against the pinned public path.
The initial assessment changed only this note. The coordinator then
assigned the Windows migration of the R65 consumer to this review.

## Selected layer equation

The first probe used the R64 pairs. The unassisted local step hit
the default recursion limit on the recursive comparison. A separate
`#reduce` of the full closed `sourceCodeSize` application also hit it.
No limit was raised. The subsequent baseline uses the two public R65
budget properties with the four supplied `rfl` equalities for their
prices and nesting. These present the same rotation body price and zero
depth used by the coefficient.

After those equalities, the isolated left-left branch passed with one
additional local fact.

```lean
have layer := Eq.refl splayLayerBound
conv at layer =>
  rhs
  simp only [splayLayerBound, rotationCallBound, Implementation.splayBody,
    sourceCodeSize, primCodeSize, readCodeSize, writeCodeSize]
```

The layer remains a single factor on both sides of the recursive
comparison. Its equation exposes the actual source body size formula,
the zero-body call overhead, the maximum of both rotation charges and
the entry charge. The right side retains symbolic callee-local and
signature terms. There is no hand-chosen fixed allowance, manual count,
`decide`, recursion option, or projection from the maximum. No callee
implementation or recursive measure is unfolded to choose a price.
The input, actual descent proof and structural finish were unchanged.

```lean
ram_source_bounds +local using [rotateRightBudget.property, rotateLeftBudget.property]
  simp [splayDepthBound, Tree.height, rightPrice, leftPrice, rightDepth, leftDepth]
```

The isolated result used only `propext`, `Classical.choice` and
`Quot.sound`.

## Full induction and compaction

The first complete R65 induction with that plain `conv` and `simp only`
timed out deterministically at `whnf` in the original 800000-heartbeat
scope. The downstream unknown-constant errors and axiom reports from
that failed run are not validation. No limit was increased.

A small probe with `simp +arith only` on the same right side collected
the static expression into a sum of context sizes, field counts, callee
local counts, the original maximum twice, the call at zero and a
constant term of 304. This number was output by Lean, never supplied to
the proof. The callee-local terms remained symbolic. It is neither an
exact closed size nor an execution bound.

The separate small control checked
`unit * (smaller + 1) + fixed ≤ unit * (whole + 1)` with
`smaller + 1 ≤ whole` and `fixed ≤ unit`. Removing either fact made
`ram_bound` fail. The complete context passed and `#print axioms`
reported only `propext` and `Quot.sound`.

## Verified migration

The full theorem passed with the four R65 price and depth equalities
followed by this local equation before induction.

```lean
have layer := Eq.refl splayLayerBound
conv at layer =>
  rhs
  simp +arith only [splayLayerBound, rotationCallBound, Implementation.splayBody,
    sourceCodeSize, primCodeSize, readCodeSize, writeCodeSize]
```

The structural step above is unchanged. All branches including the empty
tree passed with the original 800000-heartbeat limit and no local
recursion-depth option. The compact equation replaced the private
allowance proof, its literal and `decide`, and both rotation comparisons.
The Windows file was checked against the tested R65 source with just
these edits. No helper bodies were unfolded. The original search
progress, call domains, cost coefficient and depth expression remain.

The locked full scratch pass appended `#print axioms` for
`splay_workDepth_at`, `splay_costBound_of_workDepth`,
`splay_depthBound_of_workDepth`, `splay_costBound_at` and
`splay_depthBound_at`. All five reported only `propext`,
`Classical.choice` and `Quot.sound`. No shared build was run here.

## Combined R69 and R70 public API

A separate small ordinary simplification probe omitted
`Implementation.splayBody` from the preceding `conv`. The remaining
equation was exactly the maximum term twice plus the zero-body call
charge, the opaque `sourceCodeSize` application to
`Implementation.splayBody` and two. This sufficed for the trivial
lower bound of two. It did not expose the static contributions of the
body. In the same probe `ram_bound [rotationCallBound]` handled the
right rotation's comparison to the maximum.

The final public integration imports
`Complexity.Computability.Ram.Compiler.Language.CostEquation`.
Before the induction the complete input to the numerical pass is

```lean
ram_cost_eq layer := splayLayerBound [rotationCallBound]
```

The shared finish is

```lean
ram_source_bounds +local using
  [rotateRightBudget.named rotationBodyBound 0, rotateLeftBudget.named rotationBodyBound 0]
  simp [splayDepthBound, Tree.height]
```

The named maximum is the only additional definition supplied to
`ram_cost_eq`. The author no longer lists the generated source body,
compiler size equations or an integer allowance. The paired helper
budgets use their checked body price and nesting directly. All four
local reflexivity facts and their hints are gone. No helper implementation
was unfolded. The mathematical progress proofs, original coefficients,
entry charges, assumptions and proof limits remain unchanged.

One full locked WSL slot 1 pass tested both public interfaces together.
All branches passed without warnings. In the same pass the five public
theorems listed above again reported only `propext`, `Classical.choice`
and `Quot.sound`. The Windows consumer was migrated to this version.
This supersedes the ordinary equation as the public proof.
