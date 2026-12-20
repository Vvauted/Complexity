# R92 · A full allowance at one function entry

[EntryBound](../../../Complexity/Computability/Ram/Compiler/Language/EntryBound.lean)
imports `WorkDepth`. The new proposition records `2 ≤ work` and the
original statement judgment with allowance `work - 2` and unchanged
internal depth. The lower bound is essential even for a zero-cost body.
It rules out accepting a one-instruction allowance by natural subtraction.

`EntryWorkDepth.of_body` takes `h`, `budget` and `capacity`. Its comparison
is `work + 2 ≤ work'`. This pays initialization and justifies increasing
the statement allowance with `StmtWorkDepth.mono`. The caller never has
to put the desired bound into a particular additive form.

`FunctionWorkDepth.of_entry` takes `body` on the original precondition,
arguments and heap. The proof applies `FunctionWorkDepth.of_stmt` to
the residual allowances and uses `mono_bound` with `Nat.sub_add_cancel`
at each admitted entry. It adds no internal frame, does not charge
initialization twice and supplies no realizability or launch evidence.
No tactic or global simplification rule changed.

## Checks

The isolated slot 2 check used pinned WSL imports, the exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2 EntryBound.lean`. It passed at the
existing settings. Scratch applications addressed `case h`, `case budget`,
`case capacity` and `case body` by name. They covered exact initialization,
independent enlargement of both allowances and reassembly at a variable
entry. A direct contradiction excludes an entry allowance of one.
Guards rejected an underfunded body and insufficient nesting.
`#print axioms` on both public theorems reported only `propext`,
`Classical.choice` and `Quot.sound`.

An initial copy check found that the new file was one directory above
the module root. It was moved to the linked path and its contents were
checked against the passing scratch source before the second copy.

The second scratch file used the Windows module directly and left
two negative cases unguarded. Its only diagnostics were `case budget`
with `n + 2 ≤ n + 1` and `case capacity` with `d + 1 ≤ d`. In the same
file the input-dependent target `2 + work args heap + slack` closed
after applying both rules. With no prices specified at `of_body`,
`case h` fixed the work and depth from the supplied statement proof
before either comparison was solved.
