# R90 · Read through a conditional offer

## Independent check

Use [OfferCells](../../../Examples/Language/OfferCells.lean) with arbitrary
natural-number views and the original two hypotheses
`h.read xs i = .ok a` and `h.read ys j = .ok b`. Use
`⟨Ops.relay_args xs ys i j v, h⟩` for both judgments on `Ops.relayBody`.
No separation, descriptor equality, intermediate heap or predicted read
is available to either call selector.

* Prove `TotalWP` with impossible fallthrough and the complete returned
  `cellResult a b xs ys i j v h out s.heap`. Run
  `source_path +local calls [lower_at]` before naming any conditional.
* Prove `StmtWorkDepth` with `ram_source_calls +local using [lower_at,
  lowerBudget.property]`. For `charge := callCost Ops.program Ops.lowerId
  lowerBudget.price.val`, retain `charge + (charge + 4)` and depth one.
  Check the original relay budget by adding the two initialization
  instructions. Keep `cells_execute` and its launch unchanged.

Let X and Y denote the object and absolute offset of each cell. The
second offer is a. Its read must discover `if X = Y then min a v else b`
on the actual first successor. R88 attempted to reuse b. Record the first
unresolved input on either path. Test ordinary `heap_frame` separately
on a requested conditional read, without feeding a proof to selection.

After the calls, write t for that conditional. The right read is
`min t a`. Ask `heap_frame` for the reverse left read with payload
`if Y = X then min t a else min a v`. Under Y = X, t is `min a v`,
so `ite_eq_right_iff` and minimum absorption suffice. Compose the two
singleton frames with `trans_union`. Keep the original return, both
final reads and the union frame. Reject a missing right read and either
unconditional payload for unknown overlap. Check axioms on success.

## Other existing alias cases

* `LastStore.Ops.probe` crosses two writes and reads a second view.
  The latest matching location wins, including coincident writes.
* `BorrowedWrite.Pair.exchange` reads both old values before its two
  imported writes. The second writer observes the first update even
  when the descriptors differ. Its whole-view proof uses richer data
  than a single conditional read.
* `Offer.lower_read` in `OfferPrefix` covers repeated updates over a
  linked history. Its prefix induction and mathematical minimum are
  separate from recovering one reached read.

These are inspection references. The private relay probe is prepared
for slot 2. No Lean runs or public proof edits before the gate.

## r90-integrated results

[CallFamilies.twoViews](../../ComplexityDocs/Verification/CallFamilies.lean)
passed on the first private attempt with the two commands above. Both
selectors inferred the conditional payload at the actual intermediate
heap. Neither path required a handoff proof, an explicit specialization
of `lower_at`, an alias split or a new adapter. The paired comparisons
closed by reflexivity. The existing chapter checks the function work
and nesting against `relayBudget` by definitional equality.

The source path returned the exact conditional result and the final
right read. After both calls, ordinary `heap_frame` proved the requested
reverse conditional for the final left read. The remaining author steps
were the minimum identity under reverse equality and `frame.trans_union
last`. The complete postcondition is the original `Offer.cellResult`.
The chapter introduces names for the addresses and payload only after
the path closes both call inputs.

In private unguarded negative checks, removing the right entry read
gave `cannot determine the source parameters at Ops.lowerId, supply the
instantiated contract` on each path. With only the singleton frame,
changed read and prior right read, `heap_frame` failed on each of
`middle.read ys j = .ok b` and `middle.read ys j = .ok (min a v)`.
The corresponding conditional goal passed in that same context.
There were no heartbeat failures.

The final Windows chapter copied to private WSL slot 2 passed without
warnings using the pinned modules, exclusive lock, `LEAN_NUM_THREADS=1`
and `lean -j2 CallFamilies.lean`. Scratch-only `#print axioms` for
`sameCell`, `lowerFrom`, `decrease` and `twoViews` each reported only
`propext`, `Classical.choice` and `Quot.sound`. No launch proof or
compiled program changed.
