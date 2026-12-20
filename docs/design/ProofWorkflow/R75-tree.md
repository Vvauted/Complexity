# R75 range update cut

## Smallest consumer

Use `Beats.program` and `Beats.chminId` on the same exact argument and
heap predicate as `chmin_total`. Quantify over the views, bound, index,
interval, query, cap, heap, observed maximum and runner-up, result and
final heap. Take the premises of `Visit.cut` directly. Its conclusion
alone has the same visit count and recursive depth as a skip.

The two pairs in order are the uniform `function_budget%` certificate
for `Beats.routeId` with `route_total lo hi ql qr cap x a h`, then the
one for `Beats.lowerId` with `lower_total update`. The functional inputs
are exact even though the conditional helper prices are uniform.
Infer a `FunctionBudgetOn` whose property is a `FunctionWorkDepth`.
Expect internal depth one. The two nonrecursive helpers share the slot.

## Request to the driver author

1. Advance across both successful reads at the entry heap before taking
   the first pair. Match the buffer and index as well as the heap.
2. Open the actual route postcondition `tag = action lo hi ql qr cap x a ∧ k = h`.
   Combine it with `act : action lo hi ql qr cap x a = 1` through both
   primitive bindings. Select the false arm of `tag == 0`, then the true
   arm of `tag == 1`. The branch selector needs the equality chain even
   when neither direct Boolean test occurs in the context.
3. Retain `k = h` for the exact lower input and use its actual output
   heap at the return. Infer both call charges, local work, function
   initialization and the maximum depth before closing the two bounds.
   No recursive certificate should be requested for this path.

The existing paired dispatcher expects a call or call sequence at each
pair. The initial read and the primitive binding after routing both fail
that shape check. The domain macro also introduces the generated arguments
and an input proof. It must relate the actual locals and heap to that
input before matching reads. Interactive use may instead destructure the
input explicitly.

## Checked manual baseline

Private `Cut.lean` imported the pinned `Machine.Source` and `CallBudget`.
With the slot 2 exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`, the
final file passed at unchanged settings. `#print axioms cutBudget` reported
only `propext`, `Classical.choice` and `Quot.sound`. A separate equality
for arbitrary parameters checked `(cutBudget mx snd fx fa act update).depth = 1`
by `rfl`. The complete work field was inferred from the rules, including
both lowered `callCost` applications and `FunctionWorkDepth.of_stmt`.
No supplied numeric work allowance or assumed callee price was involved.

The scratch definition retained `Visit.cut mx snd fx fa act update`.
The size premises `fx` and `fa` support that witness. Conditional instruction
and nesting bounds alone do not use those inequalities. After opening the
exact input, `fail_if_success ram_source_calls using [...]` confirmed that
the current two-pair dispatcher could not start. The domain macro delegates
to that same dispatcher. It was inspected separately in source.

The manual proof constructed the two projections. Each repeated the
following reasoning without a private helper.

* Apply `read_of_success` twice. Identify each fresh cell with the observed
  value using `Except.ok.inj (hv.symm.trans mx)` and its counterpart for
  `snd`. Substitute those fresh values into the actual call arguments.
* Apply `call_of_spec` to the routing resource projection and exact
  `route_total`. Prove the uniform input and the two exact input equalities.
  Introduce `tag k post`, derive `have eq := post.1.trans act` and
  `have kept : k = h := post.2`, then `subst tag k`.
* Apply `letPrim`, `ite_false`, `letPrim`, `ite_true` with reflexive tests.
  Use the lower resource projection and `lower_total update` at the
  recovered heap. Prove both inputs again. The return rule works at
  every actual returned result and heap, so its price needs no further
  projection of the lower postcondition.

Two elaboration failures mattered. Destructuring the input with two
`rfl` patterns tried to clear an enclosing dependency on the heap.
Naming the equations and using `subst args heap` eliminated the fresh
variables instead. Writing `tag = 1` directly requested an unavailable
`OfNat (Value Beats.signatures[Beats.routeId].result) 1` instance.
Inferring the equality from transitivity preserved the typed result.
Only the corrected run is validation evidence.

## Existing measured route and limits

`Machine.Layer.layer` already handles the reads and cases with
`arena_return_step +reads` and `arena_call +guards`. It uses
`routePrice.property` and `lowerPrice.property` to supply `ArenaReturns`
with descriptor, arithmetic, width and cursor obligations. It covers
all branches with symbolic child prices. The new baseline establishes
conditional bounds for a realized return on the cut domain. It supplies
no ready execution, represented launch or word-fit proof. Retain the
measured route for those obligations and `chmin_total` for totality.

For integration, check that dropping the tag or heap equality blocks
selection or the exact lower input, and that the wrong helper, a missing
pair or a smaller inferred allowance cannot close the same proof.
The split would additionally require two pushes, then two child calls
and a pull linked through four intermediate heaps. It was not needed
for the two-contract baseline. Await the paired path API before further
consumer checks.

## First r75-chain check

The complete macro and the depth-one check passed. With only the tag
projection of the route postcondition, the lower call reached its input
and correctly left `heap✝ = h` unsolved. The missing evidence is the
router's heap identity. The first negative test used `fail_if_success exact`
and Lean reported both the unsolved input and apparent tactic success
during term recovery. The test harness needs strict elaboration here.
No additional driver rule is needed for that obligation.

The first interactive controls exposed two test issues. With open
budget metavariables, `clear act` stopped before the selector ran.
Generalizing the whole work projection before entry also hid the
initialization charge needed by `ram_source_calls_intro`. Retaining
`x < B → action lo hi ql qr cap x a = 1` alongside `fx` still allowed
the chain to advance. The final control opens the fixed paired goal
first and then clears `act` without saving an implication.
Also `ram_source_calls using [(routeBudget.property, route)]` can
successfully advance a prefix. Testing for an immediate error rejected
that legitimate partial progress. Check for failure of full closure
when the lower certificate is missing.

## Public consumer

`Examples/Language/SegmentBeats/Machine/CutBudget.lean` now derives
`routeBudget` and `lowerBudget` from the declared helpers and uses
`function_budget%` on the exact `chmin` domain with their two contract
pairs. No read substitutions, branch proofs, heap rewrites, numerical
work allowances or private proof adapters remain in the derivation.
The caller supplies both reads, the cut equation and the `Lower`
witness. The data bounds remain arguments for compatibility with the
source domain. The joint check uses them in `Visit.cut` to derive
totality via `chmin_total`, alongside the inferred paired property.
`cutBudget_depth` proves internal depth one by reflexivity.

The interactive checks use the identical entry and inferred work.
Dropping the guard, keeping only heap identity, or repeating the
router as the second pair fails dispatch. With only the tag, or with
the second pair omitted, the full goal cannot close. The complete pair
list closes the same goal. Both reduced postconditions follow from
`FunctionTotal.consequence` on the actual route theorem.

The final private slot 2 check against r75-chain passed without Lean
warnings under the original settings. Scratch `#print axioms` for
`cutBudget` and `cutBudget_depth` reported only `propext`,
`Classical.choice` and `Quot.sound`. The published source matched
the checked text after removing those commands and normalizing line
endings. No umbrella or measured proof changed. Shared integration,
the recursive split and separate smaller-allowance probes remain
outside this check.
