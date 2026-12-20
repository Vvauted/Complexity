# R62. Measured updates of column views

## Plan

The helper proof author owns `lowerPrice`, `pullPrice` and compatibility
for `storeThen`. The semantic rule and opt-in measured pass belong to
the other authors. Keep the public signatures, inferred prices and
resource settings. Use isolated pinned WSL scratch under slot 2.

First apply `arena_return_step +reads using [fit]` to the original
`Lower` and `Pull` constructor facts without per-read range adapters.
Inspect the next effect and retain the original explicit stores as a
control. After the public access pass is available, follow the actual
successful stores. Keep the identity `x - (x - cap) = min x cap` and
the branchwise equations for maximum, runner-up and multiplicity.
The caller supplies the descriptor and arithmetic ranges. Neither a
successful store nor an unchanged descriptor licenses a later stale read.

Check disconnected heaps, payload, cell and range mismatches separately.
Compare inferred charges by definitional equality and inspect axiom
dependencies. Keep the public natural-cell, unchanged-cursor theorem
as a direct specialization of the general write sequencing rule.

## Existing read pass

Both isolated definitions passed with `arena_return_step +reads using [fit]`
in place of the explicit reads and the following pure step. No individual
descriptor or value range remained at either first store. The only
remaining goal in each case was an `ArenaReturns` judgment for a
`Stmt.seq` beginning with `Stmt.write`, with equal cursors and an open
continuation price. In source coordinates the selected equations are

```lean
first : h.write t.mx p (x - (x - cap)) = .ok k
ws : h.write t.sm p (ls + rs) = .ok h₁
```

The first equation uses the author's minimum identity. The second
precedes the branch. After sequencing `ws` explicitly, a second
`arena_return_step +reads` supplied `x < y` and `y < x` by assumption
in the strict branches. In the third branch `omega` established equality.
The original `storeThen` chains finished these controls. Dropping the
count read or breaking the common input heap prevented the same pass
from reaching the first store. The read pass does not sequence writes.

The scratch checks used the shared pinned public path, `LEAN_NUM_THREADS=1`
and locked `lean -j2 Helpers.lean`. Scratch `#print axioms` for
`lowerPrice` and `pullPrice` reported only `propext`, `Classical.choice`
and `Quot.sound`.

## Migration on the public access pass

The existing `Arena.Measured.ReturnStep` import suffices. In `lowerPrice`
the minimum identity rewrites only the payload of `first`. The pass
then consumes the entry reads, the store from `h` to `k` and the sum
store from `k` to the final heap. The product bound is supplied by the
original trace. No intermediate state or range adapter is needed.

In `pullPrice`, `arena_return_step +access using [fit]` consumes the
six reads and the sum store from `h` to `h₁`. It stops in each branch
before the maximum store. The strict comparisons are available by
`assumption`. Equality still follows by `omega` from the two negative
comparisons. The author rewrites `wm`, `wb` and `wc` using the chosen
maximum, `runnerUp`, `multiplicity` and the existing `max_diff`.
`arena_return_step +access` then follows the actual stores through
`h₂` and `h₃` and charges the return. No extra guards or explicit store
chains remain. The trace and its numerical bounds remain prerequisites.

The direct specialization of `ArenaReturns.write_then` initially warned
that `ip` was unused. The public `storeThen` retains the named argument
for existing callers and explicitly acknowledges it with `have _ := ip`.
The shared theorem derives index fit from successful access and buffer
fit. Its tail is instantiated at the original cursor. Neither price
definition calls the compatibility theorem.

## Validation and limits

In separate scratch controls, `solve | arena_return_step +access using [fit]`
failed after dropping the count read, the first or last store, the sum
read's value range or the product range. A fresh target entry heap,
an unrelated heap in the last store and a generalized final payload
also prevented closure. Dropping the descriptor evidence and running
without hints failed. The read-only pass did not complete the update.
The strict left branch of `pullPrice` still required the runner-up
store, and the equality branch rejected a disconnected final count
store. Each intact path closed. Neither helper reads again after a
store, so the stale-read control concerns the entry heap only.

The original definitions were elaborated in a separate namespace in
the same scratch module. Both `lowerPrice.val = Original.lowerPrice.val`
and `pullPrice.val = Original.pullPrice.val` passed by `rfl`. These
prices are selected before the universally quantified inputs. The
checks use no concrete width, cursor, data, or heap instantiation.
For each price Lean also proved `¬ price ≤ price - 1` by decision,
so weakening via `ArenaReturns.mono` cannot justify that reduction.
This is a comparison of certificates, not an execution lower bound.

The migrated file matched the tested source. The complete module
passed the pinned, locked WSL check without Lean warnings. Scratch
`#print axioms` for `storeThen`, `lowerPrice` and `pullPrice` reported
only `propext`, `Classical.choice` and `Quot.sound`. The original
heartbeat setting was preserved. Downstream integration remains with
the coordinator. No `Layer` or `Source` edit or shared build was made.
