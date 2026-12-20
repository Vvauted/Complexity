# R73 checked guide for source paths

## Author task

Prove that a store followed by a read returns the newly stored sample
when it falls below a limit. A normal exit would execute a second store
to cell one. The proof must work even when only cell zero is available.

The chapter imports only `Complexity.Language.Verification.Path`.
`checkSample` and `storeSample` are source statements. There is no private
WP adapter. The author supplies the successful write to `finish` and
`sample < limit`. The hint `Heap.read_write written` derives the read on
that exact heap. The tactic follows the lexical bindings and the true
branch. The two reflexive obligations identify the returned sample and
the final heap. Normal completion would require `False`.

## Controls

The checked example includes an earlier read of another buffer expression,
a read of the right cell and payload on the old heap, and a write with
another payload. These expressions need no extra alias or inequality
assumptions. Removing the matching write while retaining the read, removing
the comparison, and omitting the read on `finish` each prevent the complete
proof. After the store, `change` checks that the reached statement is
`checkSample limit` with the original locals and heap `finish`. Retrying
without evidence fails on the first operation. Adding just the read
resumes the proof with the original comparison still available.

## Validation

The private draft passed. The copied Windows chapter and all controls
then passed under the pinned public imports in WSL slot 2 with the
exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. The final control
uses a distinct variable for the competing write's output heap.
Scratch `#print axioms ComplexityDocs.Verification.SourcePath.returnSample`
reported only `propext`, `Classical.choice` and `Quot.sound`.

An additional scratch example kept the matching write and comparison
inside a conjunction and removed their standalone hypotheses. With
`trace.Complexity.sourcePath` enabled locally, the successive stops were

```text
[Complexity.sourcePath] stopped at @Stmt.write: failed
[Complexity.sourcePath] stopped at @Stmt.ite: no direct evidence for sample < limit
```

Restoring the write and supplying its read reached the second stop.
Restoring just the strict comparison then proved the return with the same
two reflexive obligations. No supported step failed with its evidence
present. The flag store on the other path still needs its own successful
access. This source proof supplies no machine capacity or cost bound.
