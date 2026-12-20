# R58. Follow array links on the heap reached by a store

## Design

The existing `PathEvidence.splice` reads a link and uses its value as the
index of a second load. The independent check starts that path after a
write to another view. This exercises the heap and evidence reuse parts
of the 25/25/20/15/10/5 priorities. No program or representation was
added. The coordinator owns size extraction in `PathTactic`.

## What the author supplies

The private chapter theorem `afterStore` gives a dense-table alternative
to the earlier live-index proofs. It supplies `xs.Contents h a`,
`a.size < 2 ^ w`, a pointwise link bound by `a.size`, the actual
write from `h` to `next` and separation from the written view.
The earlier chain theorems keep their original domains.

After unfolding the existing entry coordinates, `arena_path` closes the
proof directly. No private helper, manual `size_eq`, explicit frame
transport, read specialization or final arithmetic pass is needed.
The entry fact relates the descriptor to the mathematical size. The
payload proof separately follows the two reads through the disjoint
store. A shared backing object is allowed. The path's own stores occur
after those reads and its return uses the saved local.

## Validation and limits

The complete chapter passed with the public R58 path build in isolated
WSL scratch `agents/r58-guide`, using the pinned public Lean path,
`LEAN_NUM_THREADS=1`, `lean -j2 -R docs` and the exclusive slot 2 lock.
There were no unexpected failures. Removing the observation, size room,
link bound or separation individually prevented complete discharge.
In particular the old contents and unchanged descriptor alone cannot
bound a replacement through a possible alias. Scratch `#print axioms`
reported only `[propext, Classical.choice, Quot.sound]` for `afterStore`
and `exposed`.

The check concerns fixed-cursor word safety along successful executions.
It does not establish their existence, preserve arbitrary contents,
price the path or prove a physical memory bound.
