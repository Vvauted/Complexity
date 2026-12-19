# R26 independent check · destructive dequeue

## Frozen before loading the candidate

The author owns the example and comparison. The coordinator supplies the
compiled tactic. This is a source heap contract for two concrete writes
followed by an arbitrary framed recycling step. It makes no RAM cost claim.

Keep `Ready` and `dequeue` fixed. Three successful reads give the old head,
successor and old destination. The indices differ and the destination view
is disjoint from the queue. No ordering, distinct object IDs, array contents
or successful writes are assumed. Construct the two writes in order.
Check zero before recycling. Only the destination and successor cells are
excluded from the callback footprint, so the head may be recycled.

## Manual baseline

Locked WSL Lean accepted the manual proof and four `fail_if_success heap_frame`
checks. With both input facts explicitly projected, the destination goal
reported “expected Buffer.Contents, Buffer.Disjoint or a PreservesOutside goal”.

| Read goal | Manual evidence in backward order |
| --- | --- |
| Destination before delivery | Disjoint clear, initial availability |
| Cleared head before recycling | Disjoint delivery, read back clear |
| Delivered value after recycling | Frame, read back delivery |
| Successor after recycling | Frame, disjoint delivery, unequal cell clear, initial successor |

Total of three disjoint transports (two symmetry uses), two readbacks,
two frame projections and one unequal-cell transport, six equality
compositions and one offset cancellation. Both write witnesses use
`Heap.write_exists_of_read`. No private lemmas. The two local projections
on the first goal expose the old tactic's inputs for the diagnostic.
`#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

## Acceptance

Replay the four goals without changing the contract, write order or callback.
Count any required projections or residual proof work. Keep rejection checks
for missing evidence and a wrong readback. Compare axiom dependencies.

## Initial candidate replay

The first replay closed only destination availability. It failed for
the cleared head and successor with `heap_frame using [ready]` and for
the delivered value with plain `heap_frame`. With separation and the
initial successor exposed, `heap_frame_steps` left respectively the reads
of the head at a, the destination at b and the successor at b.

The initial checked version named four intermediate reads (head at a, destination
at b, successor at a and b). The single-step successor proof still failed
with offset inequality alone. Supplying inequality of absolute location
pairs, derived by projecting the second component and cancelling the
offset, worked. No extra hypothesis or private adapter was added.

Eight tactic calls replace the eight manual rule applications and six
compositions. The author still constructs both writes, stages the history,
proves the location inequality and supplies the callback exclusions through
the contract. This removes lemma selection but leaves substantial routing
work. Next check whether recursive pointwise search can consume a preceding
write directly and lift local index inequality on a common handle.

Locked WSL Lean accepted the staged proof and rejected both a wrong
readback and preservation without separation inside `fail_if_success`.
The successful replay printed the same three axioms as the manual version.

## Revision B

After refreshing only the automation dependency under the shared lock,
the original direct replay closed all four goals. The retained proof uses
`heap_frame using [ready]` for availability, the cleared head and the
successor, and plain `heap_frame` for delivery after recycling. The four
extra intermediate reads and the location inequality proof are gone.
The author still obtains both writes from successful reads, including the
destination read needed to justify the second write, and introduces the
callback frame and exclusions. The contract and write order are unchanged.

| Check | Initial candidate | Revision B |
| --- | --- | --- |
| Direct read goals closed | 1 of 4 | 4 of 4 |
| Read 1 immediately after writing 0 | Rejected | Rejected |
| Preserve the old destination without separation | Rejected | Rejected |
| Read 0 immediately after writing 0 | Accepted | Accepted |

Both negative checks use `fail_if_success` in the same context as the
positive readback. Locked WSL Lean exited successfully with no residual
goals or warnings. `#print axioms` for the direct proof again listed only
`propext`, `Classical.choice` and `Quot.sound`.

## Revision C

One locked WSL replay in the same private scratch with the automation
module from `driver26c` passed the unchanged suite. All four direct read
goals closed. The tactic rejected reading 1 after writing 0 and preserving
the old destination without separation. It accepted reading 0 after
writing 0. Lean exited with code 0 and no Lean warnings or residual goals.
`#print axioms` for `dequeue` listed only `propext`, `Classical.choice`
and `Quot.sound`. No changes to the example or proof were needed.
