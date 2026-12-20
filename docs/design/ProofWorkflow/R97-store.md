# R97 • A cache miss writes, a hit returns immediately

The [checked guide](../../ComplexityDocs/Verification/ObservedBranches.lean)
imports the existing `FunctionPrice.Cache.fill`. It reads a natural cell,
tests for zero, and either writes and returns a fallback or returns the
old value. The only local abbreviation names the original `ArenaReturns`
goal at depth zero and the same cursor. There is no new program or
proof adapter.

## Observations and prices

On a miss, `arena_measure using [effects]` consumes the zero read and a
successful write of the fallback from that same heap. On a hit the
measured body needs the read, the old value's range and its nonzero
proof. It needs no store or fallback range. Both paths keep the length
bound. The driver recovers the index range and follows the actual guard
without requiring the author to open the generated locals.

Lean inferred both charges before the runtime inputs were introduced.
The read and comparison cost 5 and 4. A hit adds 4 for the return and
2 for the false path, totaling 15. A miss adds 5 for the write, 2 for
sequencing, 4 for the return and 3 for the true path, totaling 23.
The checked `function_cost%` equality adds 2 for initialization. Launch,
argument ranges, source totality, external call and halt remain separate.

With a symbolic read and both paths supported, the fixed allowance 23
passed directly. The initial variant using `miss.val` left the inferred
maximum bounded by `↑miss`. Ordinary `exact Nat.le_refl _` closed it
by conversion. This is a named-price arithmetic limitation. The guide
checks `miss.val = 23` and uses the explicit allowance.

## Slot 2 validation

The copied Windows guide passed with the pinned public modules and the
exclusive lock. `#print axioms` on `hit`, `miss` and `eitherPath` reported
only `propext`, `Classical.choice` and `Quot.sound`.

Unguarded private checks showed the actual residuals.

* A store at another heap left the reached `Stmt.write` on the original
  heap and an unresolved tail price.
* Removing the fallback range left `fallback < 2 ^ w` at both the write
  and the return.
* Paying 22 on a known miss left the selected true branch charge bounded
  by 22.
* Paying 15 with an unknown test left the maximum of the two branch
  charges plus the read and comparison bounded by 15.

The guide retains all four refusals. No diagnostic relied on a timeout,
changed limits, shared build or registration edit.
