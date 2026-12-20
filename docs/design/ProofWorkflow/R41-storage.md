# R41 storage

The archive accepts represented buffers, an entry and capacity. Numbering supplies
uniqueness and positive bounded IDs. Storage will tabulate both child roots by
ID, prove reads by subtree restriction, and use three registered arrays and the
standard reserved cursor. Width must cover input, code, stack and all requests.
Host loading is outside the calls. The heap bound must ignore query count.

The reference split is 25/25/20/15/10/5 for storage, evidence reuse, calls,
control flow, bounds and diagnostics. This assignment concentrates on storage
and reuses the archived sequence capacity and the generic input layout.

## Result

`Complete.prepared initial key qs unique dense wide` returns keys, left, right,
heap, limit, placement and entry. Its conjunction gives Input, HeapRep, three
length equalities, FunctionCapacity, three length fits, indexed query fit and
the bound `4 * (initial.numNodes + 1)`. The actual cursor is three lengths plus
one. Use `w := Complete.sufficient initial key qs` and reflexivity for width.

The private adapter still proves child lookup by excluding the parent and
opposite subtree, identifies the three object IDs, and normalizes lengths and
cursor. Registered contents and arena proofs supply reads and target memory.
Callers need no column or capacity proof. Numbering and the history theorem
remain separate integration obligations. There is no claim on loading time,
minimal width, or actual touches.

## Checks

WSL inherited the library directory, so a second cd broke the first copy.
Lean needed explicit field projections for readColumn. Removed an unused simp
argument. The locked pinned Lean check of Storage.lean then passed cleanly.
The shared Examples path masked the scratch olean on import. A separate
scratch copy checked both public declarations with #print axioms and reported
only propext, Classical.choice and Quot.sound. A scratch empty-tree launch
with queries [0, 7] at sufficient width elaborated. A negative tactic probe
left a False goal under error recovery, so the final check directly proved
that a zero ID violates positivity and two IDs of value one violate Nodup.
The coordinator owns the shared import and downstream builds.
