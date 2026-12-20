# R42 client guards

The base API retains the launch depth. The space extension bounds the
actual call's distinct addresses. Test their combination with no algorithm
imports, timing contract or private reconstruction. Remove one premise at
a time and check the corresponding successful application in the same proof.
For two calls reuse the first memory and capacity at its actual next entry.

## Three clients and five guards

* `untimed` removes the source precondition before applying execute_within.
  Restoring it produces the postcondition and the actual heapAccesses
  cardinality bound. The feasibility proof stays available throughout.
* `largerAllowance` rejects using the old capacity for the new depth and
  separately removes the depth inequality while keeping the new capacity.
  With both, mono_depth supplies an address bound for every member.
* `resumed` removes the new arguments' fit while retaining the previous
  capacity and memory. The successful launch uses first.heap and
  first.nextEntry. The first call's address count proof fails at the
  second call's goal. The second call's own proof closes it.

All five fail_if_success checks have a positive control at the same goal.
They check generic applications with independent parameters. They do not
assert that distinct calls always touch different sets of addresses.

## Cost and checks

No client constructs a measured execution, reconciles durations, supplies
a time contract or unfolds the compiler. There are zero private adapters.
The remaining client work includes specifying feasibility, source contracts,
launch conditions and any larger allowance. The resumed client supplies new
argument fit and both input predicates at the actual intermediate heap.

The first build flagged two unnecessary sequence-focus combinators.
Replaced them with explicit goal handling and matched positive applications.
The final locked Lean -j2 module check against public pinned imports passed
without warnings. A separate locked scratch copy with #print axioms for
all three theorems reported only propext, Classical.choice and Quot.sound.
The coordinator owns the shared import.
