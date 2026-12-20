# R53. One history for repeated conditional offers

## Recommendation

Keep the existing fixed-placement API. The independent array consumer
already builds the richer history once and projects weaker results.
There is no repeated launch proof or missing transport rule here.
The proof author reviewed existing consumers and tested composition in
isolated scratch. The coordinator retains ownership of integration.

## What the author proves

In [OfferSeries](../../../Examples/Language/OfferSeries.lean),
`lower_history_within` takes initial contents, represented memory,
capacity at depth zero, legal request indices and word-sized offers.
At each call the author converts the index bound on the view to one on
the current model using `observed.size_eq`. The launch uses current
represented memory. `lowerBudget.execute_within` consumes the source
contract `lower_total model` and the current contents and index proof.
Its single result supplies the old value, cell update, payment and
`Within 0`. The next model must satisfy `update.contents`. Repeated
indices are allowed, and a declined offer can preserve the old value.

`exists_history_with` retains the selected invocation under `h.call i hi`.
`h.heap_eq`, `h.target_eq` and `h.resumed` connect its actual heap and
halted state to the next entry. `h.steps_eq` links its runner count to
the steps in `h.post` and the address union. `lower_history` discards
the extra proof directly. A bare history does not expose that proof
for later use.

## Prefix observations

In [OfferPrefix](../../../Examples/Language/OfferPrefix.lean),
`lower_prefix` applies `sum_steps_add_potential_le_mul` with zero potential
to each postcondition's `steps_le`. Its logical frame follows from the
cell update's frame. The union of allowed writes cannot bound physical
reads or stack traffic. `lower_prefix_space` restricts the retained
evidence to the prefix using `Nat.lt_of_lt_of_le hi le`. This is the
only index transport. `History.take` reuses the same projections.

For an existing history with varying charges, the independent obligation
is the local inequality on its actual step and adjacent models.
`History.sum_steps_add_potential_le` keeps the final potential on the
left and the initial potential on the right. No potential argument is
needed for the address union. This array example provides no evidence
about choosing a common depth for a recursive algorithm.

## Other consumers

The [call-series guide](../../ComplexityDocs/Verification/CallSeries.lean)
uses a returned Boolean as the next model. Its private `advancesWithin`
proves argument fit, source behavior, payment and depth together.
The private `advances` drops the last conjunct to demonstrate
`exists_history`. A client needing both conclusions can use the guide's
`exists_history_with` directly and project as in `lower_history`.
Neither client needs a new record or an adapter to forget the evidence.
The allocating list in [ArenaSeries](../../../Examples/Language/ArenaSeries.lean)
uses a changing cursor and a different run interface. It does not
duplicate a fixed-placement obligation.

## Scratch validation

Importing the public `Examples.Language.OfferPrefix` sufficed. The scratch
theorem `lower_prefix_resources` uses the original five premises of
`lower_history_within` once. It selects one history **before** quantifying
over all `n ≤ count`, including zero. For each prefix it proves the work
bound `n * lowerBudget.steps`, preservation outside the requested cells,
and both a distinct-word bound and a strict address bound at
`limit + Ram.ABI.frameSize (programControl Ops.program)`. Host preparation
and live storage are outside this claim.

After `obtain ⟨h, kept⟩ := lower_history_within contents memory capacity legal fits`,
the proof uses `lower_prefix h le` and `lower_prefix_space h kept le`.
For a prefix address membership `mem`, the remaining proof is

```lean
simpa only [Nat.one_mul] using
  h.heapAccesses_below kept (h.heapAccesses_take_subset le mem)
```

A separate check derived the cardinality bound by transitivity from
`Finset.card_le_card (h.heapAccesses_take_subset le)` and
`h.heapAccesses_card_le kept`. This route avoids even the prefix index
transport when a common allowance suffices. No private adapter was used.

Two histories with identical parameters each accepted their own evidence.
Directly passing the other history's evidence to `lower_prefix_space h`
failed, as did asking `assumption` to supply the missing evidence after
clearing `kept`. This checks direct application without a proof relating
the histories. The initial negative-only use of the second witness drew
an unused-variable warning. Adding the matching positive control removed
it. The final isolated WSL `lean -j2 Offers.lean` check passed under the
exclusive slot 2 lock with the pinned public path. Scratch `#print axioms`
reported only `propext`, `Classical.choice` and `Quot.sound`.
