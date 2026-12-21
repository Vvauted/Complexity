# R112 One measured result from extension to the next launch

## Reuse

[Execution](../../../Examples/Language/SuffixAutomaton/Execution.lean)
already used the same `RankedLoop` certificate for `extend_total` and
`measured`. The resource proof did not need another induction over
`Walk`. The lost fact was the postcondition of the measured loop. At
the two enclosing primitive bindings and the trailing return, the older
body proof kept only a cursor and bound. Both launch proofs then needed
the separate source totality theorem to recover the answer and table.

[ReturningPost](../../../Complexity/Computability/Ram/Compiler/Language/Arena/Measured/ReturningPost.lean)
keeps the result predicate on the actual value and final heap.
`coreWithResult` uses the existing ranked measurement once and
`corePrice` projects its cost-only interface. The measured execution
itself supplies `CallEvidence` and a contract restricted to the
witnessed inputs and heap. Neither compiled path invokes `extend_total`.
That theorem still proves termination independently of any budget.

* `execute` uses `execute_certified_space` to publish the postcondition
  at the halted execution together with the seeded physical space bound.
* [Sequence](../../../Examples/Language/SuffixAutomaton/Sequence.lean)
  uses `execute_regions` to retain the smaller arena and address cover
  needed for the next launch. Each next entry comes from the preceding
  halted machine state. The invocation and halt charges are included.
* [Headroom](../../../Complexity/Computability/Ram/Compiler/Language/ArrayFunction/Headroom.lean)
  derives input admission from cell bounds, restricts the preloaded
  array to its exact prefix, and proves capacity for arbitrary raw slots
  and call depths. The client keeps the table-size arithmetic and fixed
  width policy. `compiledFromZero` also reuses the linear count bound
  supplied by `reachable`.

## Remaining obligations

The client still proves the suffix-link walk, table updates, rank
decreases, per-fragment word safety, potential estimate and physical
union bound. Input loading and delivery of request bits stay outside
the invocation chain. The capacity and width estimates alone imply no
successful execution. The representation files are a separate assignment.

## Private checks

The slot 1 WSL stdin checks passed with both inline declarations and
the built library imports. The coordinator also reported a successful
module build through `compiledFromZero`. The inspected proofs, including
`extend_total`, `execute`, `runExtension`, `Series.runLinear`,
`compiledFromZero` and the prefix and capacity lemmas, reported only
`propext`, `Classical.choice` and `Quot.sound`. The old local limit
overrides were removed from `Execution.lean`.

For an arbitrary slot, `body` was an `ArenaReturnsWith` measurement at
`args` and `heap`. Before introducing `sep : H ≤ limit`, arithmetic
could not supply the missing separation premise. With separation,
the following substitutions were rejected. The original heap and full
bound succeeded. The controls compare exact entries and prices, and
do not establish a lower bound on the minimum possible instruction count.

~~~lean
have spec := body.contract (fn := fn)
fail_if_success have stale := spec.evidence args other ⟨rfl, rfl⟩
fail_if_success have stale := body.execute_regions cap sep fits rooted wrong
fail_if_success
  have short : ArenaReturns pg w H depth (pg.body fn) ⟨args, heap⟩ cursor last (bound-1) :=
    body.returns
exact body.execute_regions cap sep fits rooted arena
~~~

Here `wrong` represents `other` in place of `heap`. Additional checks
proved that a cell containing `2 ^ w` violates admission at width `w`
and a stack starting at `2 ^ w` cannot meet `FunctionCapacity`.
The empty preloaded array was admitted at width three. Existing
dirty-row, invalid-symbol and insufficient-table controls remain.
