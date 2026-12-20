# R94 independent controls for continuation prices

## Caller and proof obligations

In private WSL scratch, the generated `Cells.caller` reads one Nat through
`readBack`, calls `bump` on that result and returns the increment. The
entry requires `h.read xs i = .ok q ∧ q ≤ limit`. Two source proofs give
the same heap back. One promises only `n ≤ limit`, the other gives `n = q`.
The bump contract requires its actual argument to equal its price index n.

I restricted the generated bump budget to this input and used
`FunctionWorkDepth.mono_bound` to add checked slack to its work and depth.
With `measure n = n + 1`, the additions were
`max (3 * measure n) (measure n + 1)` and `measure n` respectively.
The variation is in the proved allowances. Increment itself has fixed cost.
No source proof uses these allowances.

```lean
function_budget% program callerId on (caller_onArgs (ready q limit))
  +local using [reader q limit, first.property, bumpOK, variablePrice]
  upper [capped limit]
```

The only mathematical rule needed here was
`∀ n, n ≤ limit → measure n ≤ measure limit`. The caller supplied no proof
of monotonicity for the sum, product, maximum or compiler charge. Both
projections agreed by `rfl` with the exact reader priced at the cap.
With the exact postcondition at q, adding the same rule left both
projections definitionally equal to the original exact prices at q.
An inapplicable strict rule followed by the applicable rule also yielded
the same pair.

## Refusal and recovery

* Dropping the input inequality failed before pricing with
  `could not establish this part of the selected call input` at `q ≤ limit`.
* A rule facing the other way, a premise requiring `n < limit`, an
  unspecialized cap on the right, and an extra unbound Nat parameter
  each left `the continuation's work cannot be fixed before the call`.
  The first unresolved operand still contained `measure value✝`.
  An explicit hole in `upper [capped _]` produced
  `expected a fully specified theorem of the form ∀ …, lhs ≤ rhs over Nat`.
* I added `19 - measure n` to work alone and then to depth alone. Lean
  replaced the monotone occurrences and retained the subtraction.
  The depth-only failure was `the continuation's depth cannot be fixed before the call`
  at `max (↑second.nesting + measure limit + (19 - measure value✝) + 1) 0`.
  Proving `∀ n, 19 - measure n ≤ 19` separately via `Nat.sub_le` restored
  both cases. With an exact return, even this extra whole-expression rule
  and the unavailable strict rule together left the exact pair unchanged.
* I also made the subtraction the only work addition. Lean checked
  `measure 0 ≤ measure 18 ∧ ¬ (19 - measure 0 ≤ 19 - measure 18)` by
  `decide`. The cap rule alone failed at the following work operand.
  The whole-expression bound succeeded.

```lean
callCost program bumpId (↑second.price + (19 - measure value✝)) + (2 * fieldCount Ty.nat + 2)
```

## Validation

Both final private files passed under the exclusive slot 1 lock with
`LEAN_NUM_THREADS=1 lake env lean -j2` against the pinned workspace.
The negative checks used `#check_failure` with the indicated diagnostics.
The deliberately unused Nat parameter produced an unused-variable warning.
No timeout or heartbeat failure occurred. `#print axioms` reported no
axioms for the arithmetic counterexample and only `propext`,
`Classical.choice` and `Quot.sound` for the inspected budgets and
comparison proofs. I found no core defect. The generic failure for an
unfixed price does not identify which rule premise failed.
