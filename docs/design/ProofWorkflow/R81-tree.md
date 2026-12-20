# R81 direct induction over range updates

## First check

The private copy of `Visit.paired` passed without `splitBudget` or a
separate leaf budget. The statement is unchanged. It bounds work by
`toll * n + 2` and internal depth by `d + 1` at the exact arguments
and heap. Each branch uses `ram_source_calls_intro`, the ordered
`ram_source_calls` list, and `all_goals ram_bound [toll, layer]`.
No equality hints or manual leaf charges were used. The induction's
axioms were only `propext`, `Classical.choice` and `Quot.sound`.

## First blockers

The expression `route_total lo hi ql qr cap x a` is still a function
of the heap. Applying `StmtWorkDepth.call_of_spec` reported an application
type mismatch between `∀ (h : Heap), FunctionTotal Beats.program Beats.routeId …`
and the expected `FunctionTotal Beats.program Beats.routeId ?pre ?post`.

With all six specialized totality facts in scope, the two induction
hypotheses and three uniform helper properties, the resource-only
`ram_source_bounds +local` reported
`no paired resource proof for call to Beats.chminId in Beats.program`.
The local hypotheses are headed by the abbreviation `visitBound`.
`LocalBounds.candidate?` inspects the syntactic head after beta reduction.
An entry selector needs to recognize this abbreviation without unfolding
the underlying resource proposition indiscriminately.

Explicitly unfolding `visitBound` at both induction hypotheses changed
the error to `no competing domain could be proved for Beats.chminId,
select one with ram_source_bounds using`. This resource pass collects
paired bounds only. The input to the left child must be the heap after
both lower calls. A selector needs those two postconditions before
testing the child domains.

## Working ordered split

```lean
ram_source_calls_intro
ram_source_calls using [(routeBudget.property, route_total lo hi ql qr cap x a h),
  (lowerBudget.property, lower_total pushL), (lowerBudget.property, lower_total pushR),
  (ihL, chmin_total left), (ihR, chmin_total right), (pullBudget.property, pull_total join)]
all_goals ram_bound [toll, layer]
```

This replaces the whole split package and its later pointwise weakening.
The skip branch uses the first pair and the cut branch uses the first
pair followed by `(lowerBudget.property, lower_total update)`.
The driver closes the call input leaves internally. The resource domains
for route, lower and pull are `True`. Both recursive resource inputs and
all functional inputs require exact arguments and heap. Neither the
answer nor its price is needed to establish any of those domains.

## Input selection versus argument inference

Unfolding both `visitBound` and `visitInput` at the children reproduced
the competing-domain error. Calling the explicit chain with eight
inferred arguments for `route_total` in the skip case left the following
non-arithmetic goals before the work comparison.

```lean
⊢ Env.cons lo (Env.cons hi (Env.cons ql (Env.cons qr (Env.cons cap (Env.cons x (Env.cons a Env.empty)))))) =
      Beats.route_args lo hi ql qr cap x a ∧
    h = ?m.155
⊢ Heap
```

The trailing `ram_bound` reported `expected a determined Nat inequality`.
Supplying the heap while leaving the seven scalar arguments inferred
still produced that diagnostic on one goal. These probes are failed
elaborations. A residual after inference is different from feeding a
fully determined input into `ram_call_input`. A principled selector
can require a specialized router. The bare theorem family has no
distinguished binding for a new argument until it is instantiated.

## Local facts and final controls

The second successful complete induction bound the three uniform
properties once before induction. The split introduced the six
specialized total contracts once each. Both induction hypotheses were
already available, with no type edits. The remaining ordered handoff was

```lean
ram_source_calls using [(routing, route), (lowering, first), (lowering, second),
  (ihL, lhs), (ihR, rhs), (pulling, finish)]
all_goals ram_bound [toll, layer]
```

Here `first` and `second` specialize `lower_total` to the distinct
push witnesses. The same `lowering` resource is used twice. The two
`chmin_total` applications must each be paired with the matching
induction hypothesis. Their source and resource predicates agree on
the left arguments at `h₂` and right arguments at `h₃`. The push
contracts are at `h` and `h₁`, and `pull_total join` needs both sums
and `h₄`. The repeated author work is the order and matching of these
pairs, plus restating the router operands in each branch. Merely moving
the same pairs into local names retains that work.

In this run the cut branch accepted `route_total lo hi ql qr cap x a _`
with a following exact lower input. This is a fully applied term with
one inferred argument. The skip case has no such following call. Keep
the exact heap for reliable use across branches. No input solver needs
permission to guess an unknown heap from a desired bound.

Direct `ram_call_input` checks passed on the concrete router environment,
the second push and the join argument and heap conjunctions, and both
child domains using `lo + (hi-lo).div 2` against `middle lo hi`.
With a variable right entry heap `k`, clearing `returned : k = h₃`
made that input fail. Restoring it closed the same goal. The detailed
six-call induction supplies the first push and the other input checks
through the same internal leaf solver at the actual reached states.

Both successful inductions ran in isolated WSL slot 2 with the exclusive
lock, `LEAN_NUM_THREADS=1`, `lean -j2` and unchanged settings. The final
file passed without warnings and `#print axioms Visit.paired` reported
only `propext`, `Classical.choice` and `Quot.sound`. No public Lean
file changed. A future on-demand selector should recognize reducible
domain aliases, check the two kinds of input independently at each
reached entry, preserve reusable uniform proofs and reject ambiguity.
The ordered list remains the checked fallback.

## First r81-select run

The new public import failed with `expected a determined selected call input`
at `function_budget% … on … +local using …` for the split and at
`ram_source_calls +local` in skip, cut and split. Even the single
router branch with all scalar arguments and the actual heap supplied
failed. The earlier ordered version of this same branch passed. The
subsequent comparison with the failed split definition is not usable
evidence. No public consumer edit was made on this run.

## r81-data

A focused skip proof inspected the goals immediately after applying
`StmtWorkDepth.call_of_spec`. It showed `True`, the exact routing input,
the quantified continuation, and two `ℕ` goals for its inferred prices.
The proof passed once those were allowed to be inferred by the tail.
The unchanged direct induction and the unordered split definition
then passed on r81-data. There was no missing entry equation in the
positive proof. The old and new checks together reached the default
200000 heartbeat limit at `whnf`. Separating the old controls confirmed
that the combined local selection attempts still reached that limit.
No limits were raised.

## Published direct proof

With the pinned r81-data import the complete module passed after
separating the three new local refusal checks. The positive induction
needed no changes to its settings or input. It puts the three helper
properties in scope once before induction. Each branch supplies only
the applicable total contracts. In the split this is

```lean
ram_source_calls_intro
ram_source_calls +local using [route_total lo hi ql qr cap x a h,
  lower_total pushL, lower_total pushR, chmin_total left, chmin_total right, pull_total join]
all_goals ram_bound [toll, layer]
```

The driver selects both local induction hypotheses under `visitBound`,
reuses one `lowerBudget.property` at two different heaps, and accepts
the cut specifications in reverse execution order. The total contracts
still need the actual witnesses. Neither the split budget nor a private
adapter is used in the induction. The exported `splitBudget` retains
its original signature and now uses the unordered budget form. The
ordered control closes at its inferred work and depth. The original
measured proof and its readiness obligations remain unchanged.

## Refusal diagnostics

Each local refusal has a separate declaration. A second private run
removed the refusal wrappers and exposed these failures directly.

* Without the second push contract, the reached lower arguments contain
  `p + p + 1`. The only available lower contract expects `p + p`.
  The diagnostic was `could not establish this part of the selected call input`.
  Adding the second push closes the same local chain.
* With only the left sum, the right call failed with
  `no resource domain could be proved for Beats.chminId`. The ordered
  check left `heap✝ = h₃` in both resource and source inputs at the
  right index and interval.
* Keeping the sum-only and full left specifications together produced
  `multiple applicable source contracts for Beats.chminId`. Both
  apply at the left entry even though only one conveys its final heap.
* The ordered child swap compared the left arguments with the right
  arguments and required `h₂ = h₃`, followed by the reverse comparison
  and `h₃ = h₂`. Omitting the second push tried to apply the child
  rule at a lower call. The original two insufficient-allowance proofs
  are retained.

None of these diagnostics was a timeout. The accepted private file
compiled without warnings with the exclusive slot 2 lock, one Lean
thread, `lean -j2` and unchanged settings. Scratch `#print axioms` on
`Visit.paired`, `splitBudget` and `pullBudget` reported only `propext`,
`Classical.choice` and `Quot.sound`. The Windows source matched the
checked module after removing those scratch commands and normalizing
line endings. No shared build was started.
