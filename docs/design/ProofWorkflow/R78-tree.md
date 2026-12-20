# R78 recursive range update

## First paired check

The pinned call chain passed the full split in private WSL slot 2.
The actual `Visit.split` premises supply the two reads and the equation
`action lo hi ql qr cap x a = 2`. The proof keeps the data and index
bounds, both pushes, both visits and the pull. Two abbreviations name
the exact `chmin_total` input and its constant work and depth functions.
The induction hypotheses have independent symbolic work `wl` and `wr`
and internal depths `dl + 1` and `dr + 1`.

| Reached call | Resource | Totality | Heap transition |
| --- | --- | --- | --- |
| route | routeBudget.property | route_total with the observed x and a | h to h |
| lower at p+p | lowerBudget.property | lower_total pushL | h to h₁ |
| lower at p+p+1 | lowerBudget.property | lower_total pushR | h₁ to h₂ |
| chmin on the left interval | ihL | chmin_total left | h₂ to h₃ |
| chmin on the right interval | ihR | chmin_total right | h₃ to h₄ |
| pull with ls and rs | pullBudget.property | pull_total join | h₄ to f |

The helper for pull is inferred by the ordinary uniform budget form.
The exact domain form consumes all six pairs. No local rewriting of
the midpoint, generated variables, route tests, results or intermediate
heaps was needed. The list repeats lower's resource and manually pairs
each child proof with its own totality witness. The checked work includes
both reads, two comparisons and false dispatches, child-index and midpoint
arithmetic, all six compiler call charges, the return and initialization.
The depth is a nested maximum, with child contributions `dl + 1 + 1`
and `dr + 1 + 1`. The first axiom check reported only `propext`,
`Classical.choice` and `Quot.sound`.

## Induction result

The private `Visit.paired` proof passed for all three constructors with
the original `Visit t B ql qr cap p lo hi h s f n d` as its only
hypothesis. The conclusion is `FunctionWorkDepth Beats.program Beats.chminId`
on exactly the original arguments and heap, with work `toll * n + 2`
and internal depth `d + 1`. The extra two transitions initialize the
function return flag. This is the same body allowance used by `price n`
before its outer invocation and halt. The induction needs no declaration
of a uniform recursion depth. Each child proof applies at its own input.

The skip case needs the router pair alone. The existing cut budget handles
the second leaf. The split uses both induction hypotheses directly in the
new six-pair budget. `FunctionWorkDepth.mono_bound` reduces each case to
two pointwise inequalities. For route, lower and pull, the complete helper
price equals the existing measured body price plus two by `rfl`. Each
internal helper depth reduces to zero. Expanding the selected budget,
`toll`, `layer`, and in the split `callCost` and
`Ram.LocalCompiler.Function.callSteps_eq`, then distributing multiplication,
lets `omega` close the work comparison. It also closes the maximum depth
after those three depth identities. No hand-transcribed charge is needed.
The induction's axiom check reported the same three standard axioms.

## Recurrence and controls

A separate checked split lemma with arbitrary child work proves
`step.work + 2 ≤ wl + wr + toll` and
`step.depth = max dl dr + 1 + 1`. Both child function prices already
include initialization. The measured layer adds it to each child body.
Substituting `wl = toll * nl + 2` and `wr = toll * nr + 2` therefore
gives the parent allowance `toll * (nl + nr + 1) + 2`. Sequential calls
reuse one stack region. The recurrence lemma passed its axiom check.

At the same paired goal the checked controls swapped the two resource
proofs while keeping both total contracts in order, then independently
weakened the left postcondition to the sum alone, dropping its final
heap. Neither chain closed. Omitting the second push failed dispatch.
The complete list closed that very goal. Lean also proved
`¬ step.work ≤ step.work - 1` and `¬ step.depth ≤ max dl dr + 1`.
These check weakening of the inferred certificate. They make no claim
that every successful execution attains the upper work bound.

## Replacing manual arithmetic

An ordered scratch probe on the entire induction tried bare `ram_bound`,
then unfolding the selected budget and measured definitions, then adding
proof hints. Bare closure failed for both fields. Unfolding alone left
the uniform helper price projections distinct from the measured prices
plus initialization. Likewise the nested maximum retained the helper
nesting projections. Supplying the three price equations proved by
`rfl` closed split work with
`ram_bound [splitBudget, toll, layer, route_price, lower_price, pull_price]`.
For depth, `ram_bound [splitBudget, ...]` took three proofs of the form
`show routeBudget.nesting.val = 0 from rfl`. Skip work needed only the
router identity and cut work needed the router and lower identities.
Both leaf depth goals closed by `exact Nat.le_refl 1`. No explicit
multiplication distribution, calling convention lemma or `omega` was
needed. Diagnostic alternatives produced unused-tactic warnings for
unselected paths. The induction still passed its axiom check.

## Checked named form

The clean slot 2 run of the full induction passed without warnings.
`#print axioms Visit.paired` returned only `propext`, `Classical.choice`
and `Quot.sound`. The key split expression in private scratch was

```lean
function_budget% Beats.program Beats.chminId on (visitInput t p lo hi ql qr cap h)
  using [(routeBudget.named (routePrice.val + 2) 0, route_total lo hi ql qr cap x a h),
    (lowerBudget.named (lowerPrice.val + 2) 0, lower_total pushL),
    (lowerBudget.named (lowerPrice.val + 2) 0, lower_total pushR),
    (ihL, chmin_total left),
    (ihR, chmin_total right),
    (pullBudget.named (pullPrice.val + 2) 0, pull_total join)]
```

The split arm used the following proof after constructor induction.

```lean
apply (splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR).property.mono_bound
· intro _ _ _
  ram_bound [splitBudget, toll, layer]
· intro _ _ _
  ram_bound [splitBudget]
```

The price alignment in `.named` uses definitional equalities for both
fields. Only the parent comparison uses monotone weakening. With the
same named router the skip comparison took `ram_bound [skip, toll, layer]`.
The existing public cut uses plain projections. Its proof remained
unchanged and the induction used

```lean
ram_bound [cutBudget, toll, layer,
  show routeBudget.price.val = routePrice.val + 2 from rfl,
  show lowerBudget.price.val = lowerPrice.val + 2 from rfl]
```

The paired API thus needs no new arithmetic or midpoint rule for this
consumer. The remaining repetition is selecting the two lower witnesses
and matching two same-index child certificates to their exact contracts.
The fallback list is sufficient here. A proposed alternative should still
check each actual entry and retain both heap transitions.

The measured layer also transports cursor, width, descriptor and child
capacity evidence. Its split instantiates the two measured runs and proves
midpoint and child-index fit. The conditional paired proof does none of
that work. It reuses the numerical allowance without inferring readiness
from totality or deriving costs from the return equation. All checks ran
under the exclusive slot 2 lock with `LEAN_NUM_THREADS=1`, `lean -j2`
and unchanged proof limits. At this stage only the log was edited.

## Operands before conversion

Observed in the full induction with the original `.property` pairs after
`simp only [splitBudget, toll, layer, primCodeSize, readCodeSize, fieldCount]`.
The work target begins with these two prefixes. Ellipses omit continuations.

```lean
5 + (5 + (callCost Beats.program Beats.routeId ↑routeBudget.price + (4 + …))) + 2
  ≤ (5 + (5 + (callCost Beats.program Beats.routeId (↑routePrice + 2) +
      (4 + max (5 + (2 * 1 + 2) + 3) (4 + max … … + 2))))) * (nl + nr + 1) + 2
```

Write `T` for that entire expanded coefficient on the right, repeated
inside both child calls on the left. The final Nat operands of
`callCost Beats.program` at each reached index are

| Index | Selected split | Measured coefficient |
| --- | --- | --- |
| `Beats.routeId` | `↑routeBudget.price` | `↑routePrice + 2` |
| `Beats.lowerId` twice | `↑lowerBudget.price` | `↑lowerPrice + 2` |
| `Beats.chminId` left | `T * nl + 2` | `0 + 2` |
| `Beats.chminId` right | `T * nr + 2` | `0 + 2` |
| `Beats.pullId` | `↑pullBudget.price` | `↑pullPrice + 2` |

After `simp only [splitBudget]` the depth comparison is

```lean
max (↑routeBudget.nesting + 1)
  (max (↑lowerBudget.nesting + 1)
    (max (↑lowerBudget.nesting + 1)
      (max (dl + 1 + 1) (max (dr + 1 + 1) (max (↑pullBudget.nesting + 1) 0)))))
  ≤ max dl dr + 1 + 1
```

Checked conversion can compare each helper's projected price with
the **whole** measured sum, and its nesting projection with zero.
The child operands still need ordinary call decomposition and arithmetic.
The temporary proof had all three local facts such as
`have pricedRoute := routeBudget.named (routePrice.val + 2) 0`.
Both ambient-only and explicit `ram_bound` hint attempts with these
`FunctionWorkDepth` facts failed under `fail_if_success` on both fields.
The same goals closed with the price and nesting equalities. Using
`.named` in the original call list instead fixes the operands at inference.
This scratch run again passed the full induction and the three-axiom check.

## Published companion with r78-solver

`Examples/Language/SegmentBeats/Machine/VisitBudget.lean` imports the
existing cut certificate and execution proof. It reuses their original
`Visit`, `cutBudget`, `layer` and `toll`. The input abbreviation is
exact equality of the argument environment and heap. The paired bound
abbreviation supplies constant functions on that entry. No new visit
relation or machine analysis is required.

In the first integrated control the target used named prices but the
positive call list used plain projections. The final `Nat.le_refl`
comparison hit the recursion limit. The consistent named version passed
with unchanged settings. The published version uses ordinary `.property`
throughout, including the positive and negative controls. The solver
closed the work goals with `ram_bound [skip, toll, layer]`,
`ram_bound [cutBudget, toll, layer]` and
`ram_bound [splitBudget, toll, layer]`. Leaf depth was reflexive and
`ram_bound [splitBudget]` closed split depth. No helper equation,
explicit price spelling or additional resource assumption remains.

The final private pinned WSL run of the entire module under the exclusive
slot 2 lock passed without warnings. Both smaller allowances were ruled
out for the inferred split certificate. Swapping child proofs, forgetting
the left output heap and skipping the second push were rejected. The
same target closed with the complete list. Scratch `#print axioms`
for `Visit.paired`, `splitBudget` and `pullBudget` each reported only
`propext`, `Classical.choice` and `Quot.sound`. The published file
matched that source with the scratch commands removed and line endings
normalized. Shared builds and registration remain with the coordinator.
