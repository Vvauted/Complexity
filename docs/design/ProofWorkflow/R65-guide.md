# R65 uniform helper budgets in a paired caller

## Decision

The uniform budget had separate price and nesting projections. The
linking and arena execution modules used them separately. The domain
budget already provided a joint proof on its own predicate. No existing
uniform projection was found. The CallInputs guide had a private
`selector` theorem that assembled exactly this pair.

`FunctionBudget.property` imports only `WorkDepth` beyond the existing
dependencies of `FunctionBudget`. It pairs the two existing proofs at
the same program and function with the true precondition. The work
expression is `budget.price.val` and includes initialization. The depth
expression is `budget.nesting.val` and excludes the outer invocation.
Both remain conditional on realized returns. The projection adds no
execution, termination or range premise.

## Independent caller

The checked guide `docs/ComplexityDocs/Verification/CallInputs.lean`
passes `choiceBudget.property` directly to the two ordered calls in
`Bounds.clip` via the existing embedding. The imported selector can
itself call the maximum helper. The proof keeps the existing
`raiseLower` and `cap lo` source contracts, including the first result
needed for the second input. The private packaging theorem is gone.
The enclosing `FunctionBudgetOn` retains the original endpoint domain.
The existing reflexivity checks confirmed the same work as the uniform
caller and an internal depth of two.

## Checks

The module produced its own private `.olean` against pinned public
imports without a cycle. Putting the partial private package first
initially hid `Complexity.Language.Syntax`. Scratch links to public
compiled dependencies filled the missing paths while leaving the new
budget object private. The guide then passed both with that private
object and independently with the public r65-api build. Scratch
`#print axioms` for the projection and the guide's `clip` reported
only `propext`, `Classical.choice` and `Quot.sound`.

Rechecking the four negative terms in scratch without the failure
wrappers produced the intended errors.

- The imported `chooseId` source contract mismatched the imported
  `largerId` selected by the helper budget.
- The paired type with `choiceBudget.price.val - 2` rejected the actual
  full price. This checks direct proof reuse, without asserting a
  minimum possible price.
- Removing endpoint order or replacing `raiseLower` with the generic
  totality theorem left the second call's lower-bound conjunction
  unresolved.

All private checks used `agents/r65-guide`, exclusive slot 1,
`LEAN_NUM_THREADS=1` and `lean -j2`. The application authors and
coordinator own recursive consumers and shared builds.
