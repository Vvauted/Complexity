# R60. Reading a disjoint view after a scalar store

## Design and existing tools

The guide author used the public scalar store in `Buffer.Prepare` and the
existing `Ready` predicate in
[SelectedEvidence](../../ComplexityDocs/Verification/SelectedEvidence.lean).
The coordinator owns the observation interface. This example uses an
actual store on a supplied heap. No allocation, tree representation or
new relation is involved.

The input combines the reader's contents with `Ready`, which contains
separation and the reader's index bound. The other observation is a
successful evaluation of `writeProgram` at `writeArgs writer i value`.
The original `with_observations` exposes immediate proof fields but
does not turn this call into its primitive write equation. In scratch,
`simp only [write_eval_iff]` and `simp only [Ready]` on separate copies
followed by destructuring the reader input also worked.

## Checked example

`readAfterStore` selects both proofs together.

```lean
expose_observations [called, input] simp [write_eval_iff, Ready]
```

The characterization uses the known argument tuple. Simplifying the
reader input produces nested conjunctions. Their leaves supply the
original contents, separation and index bound. The proof names the
write equation and bound by assumption. The author still chooses
`Heap.read_write` for the stored cell and `Buffer.Contents.write_of_disjoint`
followed by `Contents.read` for the other view. Both reads refer to the
same returned heap. The second read includes the actual safety witness.
No private adapter, new characterization or shared library change was
needed. The original theorem and `with_observations` controls remain.

## Boundaries and validation

The checked guide rejects direct selection of a destination from an
unknown argument tuple, extraction of a successful write from just a
disjunction, and a hint containing an unresolved proof hole. A write on
the original heap does not match a fresh entry heap. Removing the
reader's readiness leaves the frame rule without separation.
In additional scratch checks the original call remained available after
selection, omitting `write_eval_iff` left the write equation unavailable,
and a frame from the selected write did not establish contents at an
unrelated final heap. These are checks of direct proof application.
The caller can still provide a missing equality or split a disjunction.

Initial checks warned about two parameters used only in rejected proof
attempts. They now have explicit underscore names. An unreachable step
in a scratch-only negative check was removed. The final complete guide,
extra controls and axiom checks passed without Lean warnings in isolated
WSL scratch under the exclusive slot 2 lock, with the public pinned
`LEAN_PATH`, `LEAN_NUM_THREADS=1` and `lean -j2`. Scratch `#print axioms`
for `ComplexityDocs.Verification.SelectedEvidence.observe` and
`ComplexityDocs.Verification.SelectedEvidence.readAfterStore` reported
only `propext`, `Classical.choice` and `Quot.sound`.
