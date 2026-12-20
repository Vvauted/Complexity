# R52. Importing a paired function bound

## Need and design

The paired driver needs a certificate at the mapped function identifier
before it can expose the imported signature to the caller. Searching
`Complexity/` for `FunctionWorkDepth` found no transfer across embeddings.
`FunctionBudget.renameCalls` handles uniform budgets. Its simplification
of constant predicates and prices would lose the generality needed here.

The proof author owns the new `Linking/WorkDepth.lean` module. The
coordinator owns the driver and its use of `ram_source_imported%`.
This part of the round addresses reuse and call composition.

## Implementation and checks

`FunctionWorkDepth.renameCalls embedded bound` pairs the existing
`FunctionCostBound.renameCalls` and `FunctionDepthBound.renameCalls`
applied to the corresponding projections. All three functions on the
argument environment and entry heap use the same reversed signature
equality. There are no private adapters, constant-price assumptions or
additional execution premises.

The isolated WSL copy passed `lean -j2` under the exclusive slot 2 lock
with `LEAN_NUM_THREADS=1` and the pinned public `LEAN_PATH`. The scratch
command `#print axioms Ram.LanguageCompiler.FunctionWorkDepth.renameCalls`
reported only `propext`, `Classical.choice` and `Quot.sound`. No Lean
failure occurred in this check.

The caller still supplies an actual-body embedding and a paired bound
for the source function. Establishing the transported precondition at
the actual call, providing the source postcondition for later calls,
and checking the enclosing budget remain separate obligations. Driver
integration and consumer validation are pending with the coordinator.
