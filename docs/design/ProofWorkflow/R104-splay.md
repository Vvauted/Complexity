# R104 Preloaded splay execution

`Compiled.lean` and `Sequence.lean` now import
`Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic`
and retain the explicit whole-table proof. The new `with [input]`
clause works both with and without that proof.

Both launches use the original `Implementation.program` and
`Implementation.splayId`. The paired bound fixes the body work and
internal depth. The independent total contract supplies the postcondition
on the returned value and heap. Both proofs keep the original theorem
statements and use the same tactic.

```lean
ram_execute launch using (splay_workDepth_at key query tree), (splay_total key query tree)
  via (program_rangePreserving w) with [input] as out post paid within
```

The driver fills the generated root and query equalities, reuses the
source input and projects its representation for the conditional
resource proof. It converts the full table theorem to the required
coverage proof and checks the launch depth. No private adapter or
second proof of the tree transition is involved.

The caller still supplies the original source record, including
uniqueness and separation. The exact-depth call receives a represented
launch and keeps both the outer call plus halt estimate and its
search-depth corollary. The sequence constructs the launch from its
code and stack capacity, argument widths and represented heap. The
author proves the comparison with `nodes / 2` from the node count
and `splayDepthBound_le_numNodes`. The same `out` supplies the post,
instruction count and `Within (nodes / 2)` used by the history.

## Checks

After the marker change, both complete Windows modules passed again
in private scratch without warnings. The sequence
import in scratch pointed to the freshly checked private object for
the single-call module. Private `#print axioms` checks on
`splay_realizable`, `splay_execute`, `splay_execute_within`,
`Complete.run_with_space` and both public sequence bounds reported
only `propext`, `Classical.choice` and `Quot.sound`. Each Lean invocation
held the exclusive slot 1 lock with pinned imports, `LEAN_NUM_THREADS=1`,
`lean -j2` and the existing options.

The updated driver rejected all eight invalid calls at the intended
premises. The two depth checks used default coverage.

* No input, a bare representation and an input for another heap each
  failed at `Input key keys left right tree heap`.
* Keeping the source input but omitting `with [input]` failed at
  `Rep key keys left right heap tree`. After a successful execution,
  `assumption` could not recover a new representation or key length
  hypothesis from the continuation.
* Changing the priced query required `query = query + 1`.
  `rotateRightBudget` on the same table failed to match
  `Implementation.splayId`.
* A zero allowance left `splayDepthBound tree ≤ 0`. Removing only the
  author’s comparison with the common allowance left
  `splayDepthBound tree ≤ nodes / 2`. The diagnostics included the wrapper
  `autoParam (splayDepthBound tree ≤ nodes / 2) FunctionWorkDepth.execute_covered_within._auto_5`.

## Default coverage resolved

On the first range update, omitting `via` while keeping `observing [input]`
made the parser treat the observation as more arguments to the source
contract. The first error was `Default.lean:27:14: Application type mismatch`.
Lean reported a list where `Heap` was expected in
`splay_total key query tree ?m.142 [?m.144]`. With the representation
already in context from `have represented := input.represented` and no
observation clause, the exact and widened calls passed the default range
check. The two depth controls still failed on the expected inequalities.

The existing `with` keyword separates the source term from the selected
facts without reserving another identifier. On the updated build, both
private calls passed with `with [input] as out post paid within` directly
after `(splay_total key query tree)`. Neither supplied `via` nor a separate
representation hypothesis. This checks default coverage at the exact
tree depth and at the common sequence allowance. The public calls keep
`via (program_rangePreserving w)` to reuse the existing table theorem.
