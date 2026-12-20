# R75 store and local assignment

## Baseline and author inputs

The R76 scratch caller used a writer returning the touched index and an
immediate reader. The guide adds a mutable copy of the returned index,
an increment by assignment and a second store before the read. Both
helpers and the whole caller have independent total source proofs.
The caller uses `TotalWP.call` twice, substitutes the first result and heap,
steps through the local binding, assignment and store, and supplies
`Heap.read_write` on that store to the reader.

The domain names two arbitrary heaps and gives successful write equations
from the initial heap to `mid` and from `mid` to `final`. No read, heap
identity between the stores or disjointness is assumed. This client
requires those store witnesses from its author. It does not derive their
existence from array contents or establish machine launch safety.

## Paired path

The unchanged `function_budget%` form takes the uniform budgets for the
helpers and their actual total contracts. It recovers the returned index
and heap from the first postcondition, prices the assignment and store,
and proves the final read input without a separate fact. No private
adapter translates locals, postconditions or budgets. The private
`heapOnly` weakening is used only to test missing evidence.

An untyped standalone `onArgs` lambda failed field resolution on `h.write`.
The shared typed predicate `ready` fixes the domain for both proofs.
Interactive `ram_source_calls` left the closed body work comparison against
165 and maximum nesting against 1. Both close by `Nat.le_refl`. The extra
two units of initialization give the inferred function work of 167.
The term form closes both comparisons itself.

## Checks

The guide checks both projections by reflexivity. The same interactive
proof fails at work 166 or depth 0. These are refusals by the derivation,
not claims of optimality. Further controls require the reader at `mid`,
expect the payload `i + 2`, or drop the index equality. Each fails.

The isolated slot 1 check passed without diagnostics using the public pinned path, exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2`. Scratch `#print axioms` for `checkTotal`
and `budget` gave `propext`, `Classical.choice` and `Quot.sound`.
For `heapOnly` it gave `propext` and `Quot.sound`.
