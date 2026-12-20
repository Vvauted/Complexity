# R62. Sequence a typed write with a measured return

## Need and design

The existing local store rule handles natural cells and fixes the final
cursor to the initial one. A returning continuation may allocate after
the store. The general rule in `Arena.Measured.ReturnWrite` imports only
`Arena.Measured.Return` and `Arena.Measured.Buffer`, so the structural pass
can import it without a cycle. It covers actual heap transfer and cost
composition in the 25/25/20/15/10/5 priority mix. The coordinator owns
the pass and publication. Consumer proofs are separate.

## Integration

Apply `ArenaReturns.write_then (kind := kind) (heap := heap)`.
The premises in order are the actual typed write equation `written`,
`bufferFits`, `valueFits` and `tail`. The equation uses
`kind.ofValue (value.eval entry.locals)`. The continuation starts at
`⟨entry.locals, heap⟩` with the original cursor and its own final cursor
`last`. The conclusion retains `last` and charges
`writeCodeSize + 2 + price`.

The initial rule asked the caller for a separate index fit. The revised
rule takes the index bound from `Heap.write_eq_ok_iff.mp written` and
combines it with `bufferFits`. This discharges the same index check in
`ArenaMeasured.write` for any cell kind.

The proof uses `ArenaMeasured.seq`, `ArenaMeasured.write` and the tail's
`mono_post` with addition monotonicity. No private helper, new execution
relation or price assumption is needed. The author still supplies the
successful store, buffer and payload fits and a returning continuation at the
updated heap. A later observation needs its own proof of validity.

## Validation

The unchanged module passed standalone in isolated WSL scratch
`agents/r62-rule` with the public pinned Lean path, `LEAN_NUM_THREADS=1`,
`lean -j2` and the exclusive slot 2 lock. A separate scratch check applied
the theorem for an arbitrary kind and independent cursors and discharged
the four revised premises in order without an index fit in context.
A disconnected tail heap, missing buffer fit, missing payload fit
and a proposed charge short by one each failed as required. The initial
scratch negative control warned that the stale tail was unused in the
successful proof. Naming that scratch premise `_other` cleared the warning.
The final checks passed without settings changes. `#print axioms` reported
only `[propext, Classical.choice, Quot.sound]`.
