# R70 independent fixed budget check

The public `Examples.Language.MixedTable` supplies the chain `query → capped → smaller`. On the enabled path `capped` reads one cell and calls the selector. I kept all three inferred budgets and the original program indices. The scratch names were

```lean
def lookupWork := readCodeSize + (callCost Ops.program Ops.smallerId smallerBudget.price.val +
  (2 * fieldCount .nat + 2)) + 2
def lookupDepth := smallerBudget.nesting.val + 1
```

The return and initialization are included. Internal nesting is one for the lookup and two for the query. The outer invocation and halt belong to `.steps`. A paired bound on `True` supplies no proof that a read is legal or the source terminates.

A direct expected type worked with no adapter.

```lean
theorem direct : FunctionWorkDepth Ops.program Ops.cappedId (fun _ _ => True)
    (fun _ _ => lookupWork) (fun _ _ => lookupDepth) := cappedBudget.property
```

For the query, `have h := queryBudget.property` followed by `change` at `h` also passed with work named by the query price projection and depth `lookupDepth + 1`.

A scratch-only `FunctionBudget.named` rewrote the two names back to the price and nesting projections using equality parameters defaulting to `by rfl`, then used `budget.property`. Both `cappedBudget.named lookupWork lookupDepth` and `queryBudget.named queryWork 2` elaborated with no projection proofs supplied. For a known target type the existing API suffices. The benefit of `.named` is keeping both names in an inferred local certificate without writing its dependent type. This small caller gives no evidence of a recursion limit.

Private WSL `Lookup.lean` passed with the pinned public modules and slot 2 lock, unchanged settings. Six `#check_failure` controls rejected query depth one, lookup depth zero, missing initialization, missing read, a Boolean depth and a lookup certificate at the query index. `#print axioms` for the proposed theorem and the direct, named and changed proofs reported only `propext`, `Classical.choice` and `Quot.sound`. No public Lean file changed.
