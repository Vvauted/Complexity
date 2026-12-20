# R63 indirect fetch with ordinary application

## Existing scope

Use the existing `Lookup.indirect`, `measured`, `observed`, `direct`
and `guarded` from `ComplexityDocs/Verification/CallObservations.lean` in
isolated WSL scratch. The first equation selects the cell at index zero
in `keys` and supplies `i`. The second selects index `i` in `data` and
supplies `x`. The buffers may alias. A range proof alone identifies
neither cell.

## Direct calls

With the existing explicit depth exercise and `arena_resume`, both
original statements passed after replacing the measured terms by
`(by apply measured first <;> omega)` and
`(by apply measured second <;> omega)`. This version still had the
original numerical `index` premise in scope. It did not demonstrate
that the returned value's range was reused.

A stronger test clears `index` after resumption. The following is the
direct proof's computational part, with `room` available from the
original theorem as usual. The scratch-only `clear` documents which
range is used.

```lean
arena_return_step
arena_call using (by apply measured first <;> omega), (observed i)
clear index
arena_call using (by apply measured second <;> assumption), (observed x)
```

The expected body fixes the program, width, limit, heap, actual argument
pack, cursor and body price. Each supplied read equation fixes the payload
before any range search. The first arithmetic pass handles zero and the
known bounds. For the second, `omega` alone did not see through
`keyFits : ValueFits w i` to prove `i < 2 ^ w`. Ordinary `assumption`
matches that proposition by definitional equality and also finds the
descriptor and value bounds. The fallback `omega` after `assumption`
was unused. The source specifications still explicitly name their
respective observed values. No general inference of an arbitrary
mathematical witness was needed or tested as a positive strategy.

## Conditional heap preservation

The weaker first specification in `guarded` still requires
`identify key seen` and `preserve allow`. Even after the returned index
is identified, the second measured proof on the entry heap cannot be
used at the as-yet unrelated intermediate heap. After substitution the
same short second term succeeds with `index` cleared. Neither an
additional source precondition nor an equality of buffer handles takes
the place of the heap proof.

## Rejection checks and validation

A first negative test nested a failing `by` inside the argument of
`arena_call` under `fail_if_success`. Lean reported both an inner
`assumption` error on `⊢ x < 2 ^ w` and apparent success of the outer
attempt. The run failed elaboration. It is not evidence of a proved
call without the range. To avoid relying on recovery, isolate the
second measured target in a scratch `have` with the actual arguments
and perform the application tests directly inside its proof.

* Removing `second` left no way for `apply measured` followed by
  `assumption` to complete even with the payload range available.
  Applying `measured first` to this target also failed.
* Clearing `dl`, `small` or the returned `keyFits` separately prevented
  closure with `measured second`. The original `index` was already gone.
* With a checked second measured proof, removing `room` or choosing
  `observed i` instead of `observed x` prevented a complete second call.
  In the weaker proof the invocation was rejected before identifying
  the intermediate heap. The original price check rejects dropping
  initialization from the first charge.

The temporary proof was cleared before the positive second invocation.
The final short version omitted the test scaffold entirely. Both variants
passed without warnings in private WSL scratch under the first exclusive
lock, with the shared pinned path, `LEAN_NUM_THREADS=1` and
`lean -j2 -R docs docs/ComplexityDocs/Verification/CallObservations.lean`.
Scratch `#print axioms` for both private theorems listed
`[propext, Classical.choice, Quot.sound]`. The price remains
`charge + (charge + 4)`, with each charge including the measured
read and return, initialization and call overhead. The original depth
exercise remains useful for teaching. This consumer needs no new
helper for ordinary application.

## Follow-up with the public CallWitness module

The second assignment tested `arena_invoke using measured, (observed i)
given first` and the corresponding `observed x` with `second`. Both
direct calls passed. The guarded variant also passed with the already
specialized `fetch_total` contract and explicit elimination of its weak
postcondition. After identifying the returned key but before proving
the conditional heap equality, the second invocation failed as required.
This form removes the need to choose between arithmetic and definitional
matching for the measured premises. It still needs the read for each
specific call and the source result selected by the author.

Added `indirectFromReads` in `CallObservations.lean` beside the unchanged
explicit proofs. Both reads are present when the wrong one is offered.
The invocation rejects the specified proof in each direction even
though the right one is available. The complete second call and
resumption also fail without stack room. A scratch attempt pairing
the second read with `observed i` instead of `observed x` could not
complete. The positive proof clears the original index bound and
retains both invocation charges, the four-step return and the cursor.

Isolated negative runs on the public API removed the payload bound,
the data length bound or both copies of the index bound. Lean rejected
the files with `could not establish this part of the source call precondition`
and respectively `x < 2 ^ w`, `data.length < 2 ^ w` and `i < 2 ^ w`.
The payload test inside `fail_if_success` reproduced the earlier nested
elaboration diagnostic. The outer test reported success of its argument
alongside the actual missing-range error. These tests were kept in
scratch and checked by the failed elaboration itself. No output from
a failed file was used as axiom evidence.

The complete updated page passed without warnings in the same exclusive
slot 1 WSL setup. Scratch-only `#print axioms` for `direct`, `guarded`
and `indirectFromReads` each reported
`[propext, Classical.choice, Quot.sound]`.

## Strict witness specialization resolved the recovery issue

Rechecked with the public `r63-strict` implementation. In
`indirectFromReads`, two strict `fail_if_success` checks now remove
`small` and `dl` independently. Each uses the correct `given second`
and checks the invocation alone. Both fail immediately as required,
without the earlier deferred error. The positive invocation and
resumption still finish after the original `index` is cleared.

The final page passed with exit 0 and no warnings under the same
slot 1 setup. The swapped witnesses, missing capacity, conditional
preservation and initialization checks passed. The exact price is
`charge + (charge + 4)` with each `charge` equal to
`callCost Lookup.program Lookup.fetchId (readCodeSize + 4 + 2)`.
Scratch `#print axioms` for `direct`, `guarded` and `indirectFromReads`
again listed only `[propext, Classical.choice, Quot.sound]`.
