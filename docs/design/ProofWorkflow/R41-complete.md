# R41 integration of ordinary splay trees

## Design and prior evidence

The archived `SplayRunHistory` already links the source heaps, actual halted
states, returns, frames and instruction counts. Its caller had to supply a
represented tree, placement, ranges and capacity. R41 keeps one such history
per width. The numbering and width are chosen once for the whole query list.

The integration theorem `splay_tree` takes an ordinary tree, a list and strict
inorder ordering. Use `number` for shape and dense IDs, storage for a valid
entry, `run` for the paired execution and potential inequalities, and the
semantic and physical space results on that witness. Check empty input,
zero as a key, branching, hits, misses and repeated access. Host preparation,
scheduling and query supply are outside the preloaded calls.

The 25/25/20/15/10/5 reference favors memory, evidence reuse and composition.
This assignment concentrates on those three by joining existing proofs.

## Proof work and limits

`returnedKey` decodes the first return word and reads the corresponding
key from the halted memory for nonzero identifiers. The singleton return
equation, `Answers.keyAt` and `Answers.hit` prove the membership test.
A miss may return a different key. `Answers.last` identifies the node.
The host need only supply strict ordering besides the tree and queries.
No RAM cost is claimed for host decoding.

Use the same `prepared` capacity and range proofs in `run` and
`accesses_card_le`. The public heap bound is an inequality. Multiplying
the fixed frame size by at most one frame per node plus one yields the
linear envelope. The cardinality counts distinct touched words, independent
of query count. It does not measure peak live storage.

WSL initially denied sandbox access. The approved scratch path and the
coordinator's pinned modules avoid any edits to shared sources. A redundant
directory change initially prevented rsync. The shared Examples package
shadowed scratch Result, so Checks waited for the coordinator's build.
Unrestricted simplification unfolded `root` before the return and key
equations applied, leaving two goals and unused simp argument warnings.
Rewriting the singleton first and keeping `root` folded fixed the proof.

## Tests

The coordinator reported green scoped builds of Result and Checks. The four
specializations prove empty accesses for zero calls on an initialized tree,
no returned key on an empty tree, two hits on key zero, and hits on both
branches plus a miss and a repeat on one history. The private check helper
only extracts results at the threshold width. The public proof covers every
width above it too. No transitive audit was run here, as assigned separately.

Locked Lean checks of both final files passed without Lean warnings. A
separate scratch probe importing the shared Checks module reported only
`propext`, `Classical.choice` and `Quot.sound` for `splay_tree` and
`returnedKey_eq_query`. The WSL localhost proxy warning did not affect Lean.
