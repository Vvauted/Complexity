# R59. Measured calls in a range update

## Design and ownership

The actual `SegmentBeats.Machine.Layer` proof follows a route decision,
a possible local cut, or two pushes, two recursive calls and a pull.
The R37 replay suggested retaining guard observations on the route.
This application tests heap evidence, domain reuse and call composition
in the 25/25/20/15/10/5 reference mix. Shared automation and downstream
builds belong to the coordinator.

## Migration and remaining work

* The module now imports `Arena.Measured.FramedCall`. Each of the seven
  call sites uses its existing measured body and total specification
  with `arena_call`. The proof no longer introduces returned values and
  heaps, substitutes their equalities, restarts the return pass or
  closes the returning call continuations by hand. The push and visit
  witnesses still require the successive heaps from `Children`.
* `arena_call +guards` at the route exposes the equalities for skip and
  cut and the two disequalities for descent. All are consumed directly
  by assumption. No global Boolean simplification remains. The remaining
  descent goals use one shared tactic block for the child evidence and
  right index bound. It runs in each generated goal's own context.
* Removing the recursive reflexivity sweeps initially left the first
  call's `input` goal ahead of the second call. The concrete environment
  contained `lo + (hi - lo) / 2` where `Beats.chmin_args` used
  `middle lo hi`. The next invocation correctly failed on that equality.
  Extending the existing unfold to `unfold middle at mid left right`
  resolved both input equations with no reflexivity sweeps. No private
  helper was added. A shared improvement would try reflexivity on a
  determined equality before frame search, leaving open parameters and
  genuine input failures untouched. That could remove the need to
  expose the midpoint in the two source witnesses.
* The author still supplies the two reads and payload bounds, descriptor
  ranges, branch contracts, update witnesses, midpoint and index
  arithmetic, totality and measured proofs. Both recursive room proofs
  and symbolic prices remain in the original contract. The statements
  of `Run`, `Children` and `layer`, compiler settings and algorithm are
  unchanged.

## Validation

The original module was saved before editing in isolated WSL scratch
`agents/r59-layer`. Each Lean process used the public pinned path,
`LEAN_NUM_THREADS=1`, the exclusive slot 2 lock and a bounded
`lean -j2` invocation. The migrated file compiled to a scratch object.
A separate scratch import reused its unchanged declarations and checked
the saved original definition under the name `originalLayer`.
For arbitrary `lhs rhs : Nat`, the equality
`(layer lhs rhs).val = (originalLayer lhs rhs).val` held by `rfl`.
Scratch `#print axioms` on both definitions and `pricePreserved` reported
only `[propext, Classical.choice, Quot.sound]`.

Three scratch `fail_if_success` controls passed. A route measurement and
specification at a different heap failed. Clearing `roomL` prevented
advancing through the recursive calls. Pairing the pull measurement
with the right child's `chmin_total` failed. The successful proof then
used the real heap, both room bounds and the pull specification.
The scratch-only control file warned about the unused alternative heap
and tactics unreachable after the intended failures. Its layer reported
the same axioms. The actual module compiled without these warnings.
