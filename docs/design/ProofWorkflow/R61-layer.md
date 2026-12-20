# R61. Read the current range before dispatch

## Design and scope

The measured `chmin` layer starts by reading the maximum and second
maximum at the current node. Its skip branch reads the sum after the
route call. The R61 application tests whether the existing observations
suffice to infer all three charges and resume at the actual effects.
This targets evidence reuse and call composition in the 25/25/20/15/10/5
reference mix. The coordinator owns the read API and publication.

## Scratch proof

After `unfold Run`, `arena_return_step +reads using [fit]` exposes the
descriptor ranges from `Fits` and uses the local `mx` and `snd` equations.
The proof no longer projects four descriptor fields, names the read kind
or manually passes the two returned values to measured read rules.
The bounds `xf` and `af` remain arguments of the route certificate.
The route postcondition restores the actual heap for the skip branch.
After obtaining the sum read and its bound from `skip`, plain
`arena_return_step +reads` checks the read and return together.

All seven call sites, guard facts, branch witnesses, heap endpoints,
recursive room arguments, child prices and the original heartbeat setting
are retained. No helper, import change, extra premise or price annotation
was needed. The author still proves successful reads, payload bounds,
descriptor fit, update relations and recursive calls.

## Validation and rejection checks

The public `r61-api.log` reported a successful build before Lean ran.
The checks used the pinned public path in private WSL scratch
`agents/r61-layer`, one `lean -j2` process at a time under the exclusive
slot 2 lock with `LEAN_NUM_THREADS=1`.

* The standalone candidate compiled with the original imports and names.
* A separate scratch comparison imported the published R59 layer.
  For arbitrary `lhs rhs : Nat`, `(checkedLayer lhs rhs).val = (layer lhs rhs).val`
  held by `rfl`.
* Removing `mx` or `snd` separately prevented reaching the route call.
  In the rejection harness only, a successful read of the same sum column
  and index at another heap returned the already fitting value `x`.
  Clearing the current sum read still prevented completing skip.
  With the correct read present, replacing the strict payload bound by
  `s ≤ 2^w` also left work. All four `fail_if_success` checks passed and
  the original evidence closed the proof in the same context.
* Scratch `#print axioms` on the standalone layer, both definitions in
  the comparison, the price equality and the rejection harness reported
  only `[propext, Classical.choice, Quot.sound]`.

No unexpected failures occurred. After the R59 commit notice, the tested
read changes were applied to the Windows layer. A direct byte comparison
matched the checked standalone scratch file after excluding only its
trailing `#print axioms` command. Shared builds remain with the coordinator.
