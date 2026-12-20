# R85 conditional work and depth from a measured return

## Status

Ready for integration. The new public module
`Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WorkDepth`
compiled in isolated WSL against the pinned public
`Arena.Realization.TransferDepth`. Its other direct imports are
`Arena.Measured.Return` and the existing language compiler
`WorkDepth`. It exports one theorem in `Ram.LanguageCompiler`.

```lean
ArenaReturns.workDepth
    (measured : ArenaReturns program w limit depth stmt entry cursor last bound) :
    StmtWorkDepth program stmt entry bound depth
```

The statement, program and entire entry, including the heap, are shared
by both projections. The theorem has no transfer premise or auxiliary
postcondition. No compiler constant, language judgment, old declaration
or launch premise changed.

## Mechanism and boundary

Unpack one measured return. The actual execution, its arena readiness,
core cost and inequality all come from this witness. For work, the
conditional claim supplies an independently realized run and its
`ExecutionCost`. Lifting that count with `price.arena limit cursor`
and applying `ArenaExecutionCost.deterministic` gives equality with the
measured core count. Transitivity supplies the bound. The two widths,
capacities, exit cursors and proof witnesses need not coincide.
`ready.depthBound` supplies the other projection, preserving the given
realization's width, final state and control.

A general `ArenaMeasured` can carry an arbitrary postcondition with no
price inequality. Its analogue would need an additional implication
extracting such an inequality. The requested returning clients already
carry it, so no more general theorem or function alias was added.

The existing `FunctionWorkDepth.of_stmt` still takes a proof for every
argument environment and heap admitted by the original precondition.
A checked scratch application allows each such input to supply its own
existential width, arena limit and cursors. Destruct the witness and
apply `witness.workDepth` inside the body proof. The wrapper adds two
instructions and leaves internal call depth unchanged. A single entry
cannot supply the rest of a domain. Launch still requires the actual
width and physical evidence.

## Checks

All Lean invocations used private WSL scratch, the exclusive slot 1
lock, the pinned public path, `LEAN_NUM_THREADS=1` and `lean -j2`.
Before the shared theorem was available a scratch-only variant took
the exact depth implication as a parameter. The Windows implementation
was copied and compared byte for byte, compiled into a private module
with the actual public dependency, then imported for the controls.
No scratch implication is present in either the public proof or the
final tests. A further check appended a concrete example and an axiom
query to a private copy at the original module path.

- A generic test applied the two projections at an independent realized
  width and capacity. Another used a measured natural return of one
  at width one, depth zero and core work four. A run at width two
  and depth three supplied its own cost and realization. The paired
  proof bounded that count and rebuilt the run at width two and depth
  zero. A separate proof rules out returning one at width zero.
- `fail_if_success` rejected a different statement, another entry and
  a changed heap with identical locals. It also rejected projecting a
  smaller symbolic work or depth, using three instead of four for the
  return, and applying the function wrapper at the unadjusted price.
- Stronger semantic checks used the realized return and its actual
  `ExecutionCost.ret` to refute a three-step bound. A supplied realized
  call cannot be rebuilt at zero depth by inversion. For an actual
  permitted returning function run with core count `steps`, the
  definition of `FunctionCostBound` rules out `steps + 1`.
- The first negative return test tried `decide` on an expression still
  containing the local environment. The test instead used the closed
  comparison `1 < 2 ^ 2`. The cost constructor also needed its explicit
  operand, entry and fit proof because the execution proof alone did
  not determine that implicit proof. The corrected controls passed.
- Final `#print axioms` for `ArenaReady.depthBound` and
  `ArenaReturns.workDepth` reported only `propext`, `Classical.choice`
  and `Quot.sound`. The full proof and controls passed without warnings.
  No shared build, registration or consumer edit was performed here.
