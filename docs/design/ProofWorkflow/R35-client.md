# R35 client · Linked-list batches

## Design

Use the unchanged `Examples.Language.ArenaSeries` and its preloaded prepend
wrapper. For arbitrary heads and initial model, supply a pointwise payload
bound and a single inequality starting at the actual model cursor. Feed
`Legal` to `Batch.execute` unchanged. Check the second request separately
for capacity and payload failures. This instance focuses on proof reuse and
composition within the round's 25/25/20/15/10/5 planning reference.

## Baseline

The best existing route given recursive legality is already one application
of `execute`. There is no execution induction to remove. For the new inputs,
a private Lean stdin check importing only `Examples.Language.ArenaSeries`
used the following proof body with the binders of `legal_of_room` in the
same namespace. The implicit model must generalize over the suffix.

```lean
  induction heads generalizing m with
  | nil => trivial
  | cons x xs ih =>
    rw [List.forall_mem_cons] at payload
    rw [List.length_cons, Nat.succ_mul] at room
    refine ⟨⟨payload.1, by omega⟩, ih payload.2 ?_⟩
    change m.cursor + 3 + xs.length * 3 ≤ limit
    omega
```

This is eight nonblank proof lines. The common execution step after
admission is one line for either route. Keeping that proof in the example
would duplicate the schedule recursion.

## Shared rules and author work

`Batch.legal_of_room` uses five proof lines including all instantiations.
`ArenaSeries.Legal.of_reservation` carries membership and splits the peak
at each successive model. The author chooses `Model.cursor`, `keep 3`,
the limit and a trivial extra invariant. The callback pairs payload and
headroom facts and proves growth definitionally from `plan.next`.
`Reservation.summarize_peak_le_length_mul` and addition monotonicity
convert the author's length bound. There is one extra import, no private
adapter and no local list induction in the client. This modest line saving
is sensitive to formatting. The practical gain is avoiding any reasoning
about suffixes. The new public example still spells out the result type.

`Batch.execute_of_room` keeps `FunctionCapacity` and `Matches` as inputs.
The original `push` and `execute` supply actual call evidence, with the
same `Run`, source evaluations, final representation, step bound, frame
bound and accessed-word cardinality. The latter gives no address extent.
The arithmetic check is sufficient only. Even empty recursive legality
holds for arbitrary models without testing the initial cursor. No general
necessity or peak-live-storage theorem follows.

## Boundary checks

With one-bit payloads and five extra words, either singleton is legal
but the second call in `[0, 1]` needs a sixth word. With six extra words
`[0, 1]` passes and `[0, 2]` fails. Both checks reduce the original
recursive predicate at arbitrary starting cursors, independently of the
new sufficient rule. They concern admission alone. The general compiled
theorem still requires an actual launch configuration.

## Verification and follow-up

The first sandboxed WSL launch returned `E_ACCESSDENIED`. Retrying with
the requested WSL permission succeeded. In the private R35 client scratch,
use the pinned Lake environment, one Lean thread setting and locked direct
`lean -j2 -o .lake/build/lib/lean/<module>.olean <module>.lean` per module.
The original ArenaSeries example and manual stdin baseline passed. After
syncing the Windows sources, Reservation, Series/Admission and BatchAdmission
passed in order, including both negative examples. No Lean failures occurred.
An independent locked `lean -j2 --stdin` importing the built client reported
`propext` and `Quot.sound` for `legal_of_room`. For `execute_of_room` it
also reported `Classical.choice`, matching the original `execute`.

Every request here keeps its full reservation. A separate client mixing
temporary and retained allocations in opposite orders would test the
additional value of peak composition over an ordinary sum.
