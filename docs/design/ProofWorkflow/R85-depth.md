# R85 transfer of conditional call depth

## Interface and existing rules

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Realization.TransferDepth`.
For `execution : Complexity.Language.Exec program stmt entry finish control`
and `ready : ArenaReady execution w heapLimit depth cursor last`,
`ready.depthBound` proves `StmtDepthBound program stmt entry depth`.
The only explicit argument of `Ram.LanguageCompiler.ArenaReady.depthBound`
is `ready`.

No existing general transfer was found. `ArenaReady.realized_of_noHeapWrites`
and `ArenaReady.realized_of_noAllocationOrCalls` construct realizations
under fragment restrictions. `ExecutionCost.realized_at_steps` charges
depth against instructions. This task needs the actual nesting allowance.
Only `Arena.Realization` and `DepthBound` are imported.

## Proof

Induct on readiness, leaving the independently supplied realization
universally quantified. For any original width, original depth, final
state and control, `ready.depthBound realized` returns a realization at
the original width with the same final state and control. Only its depth
changes. In particular, the arena width need not equal that width.

* Reuse the public statement depth rules for leaves, primitive bindings,
  tests and option cases. For a read, node lookup or slice, injectivity of
  the successful result aligns the bound value with the one selected by
  the source execution.
* For sequences and loops use `Exec.deterministic` against the erasure of
  the supplied realization. The first normal step aligns the intermediate
  state, including its heap. A different control is impossible. Test and
  iteration are aligned separately for continuing loops. A returning
  iteration uses `whileReturn` without assuming a remaining iteration.
* At a call, determinism fixes the callee's final state and returned
  value. The callee uses one less level than the caller. The continuation
  reuses the caller's allowance with the actual restored state. The
  argument range proof comes from the supplied realization.
* Allocation, node creation and scope have no corresponding constructor
  in the current `RealizedExec`. Inverting the supplied premise discharges
  those cases. No unrestricted existence of a realization follows.
  The theorem does not demand a read-only program or exclude writes.

## Diagnostics and verification

The first scratch proof failed at `StmtDepthBound.skip entry` followed by
field notation for `mono`. Lean inserted implicit arguments and looked
for `Function.mono`. Shorthand branch rules likewise resolved under
`RealizedExec`. The slice combination initially failed to infer the
constant continuation depth. Fully qualified depth rules and the explicit
`nextBound := fun _ => depth` fixed these elaboration problems. There
were no remaining logical premises.

The qualified proof passed before publication. A fresh copy of the
Windows module then compiled to a private object under the pinned WSL
path and matched the source byte for byte. Each Lean process used the
exclusive slot 2 lock, `LEAN_NUM_THREADS=1` and `lean -j2`, with unchanged
proof settings. No shared build was run.

The scratch application quantified the supplied width, depth, finish and
control independently. Guarded attempts to omit that realization or
change the program, entry, width or requested depth failed. A separate
inversion proof established that a call cannot realize at depth zero.
`#check @Ram.LanguageCompiler.ArenaReady.depthBound` confirmed the
signature. `#print axioms` for the public theorem and scratch
`retainWidth` reported only `propext`, `Classical.choice` and `Quot.sound`.
The zero-depth exclusion used only `propext` and `Quot.sound`.

A caller still needs readiness at each entry in its intended domain,
a separate work proof, and independent width, memory, capacity and
realization evidence for any launch. No compiler constant, launch
condition or existing signature changed.
