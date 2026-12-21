# R108 · Native induction checks

## Design and ownership

The [client](../../../Examples/Language/InductionChecks.lean) checks public
name resolution and elimination in the declaring module. The coordinator
owns imported lookup, generation and builds. This check uses ordinary
`source_program`, with no local aliases, extra elaborator or private trace.
It imports the source syntax and induction modules and the compiler's
`ValueFits` definition.

Choose two functions with **identical signatures**. One writes a cell and
returns its argument. The other returns early at zero or calls the helper
and recurses on its result minus one. A signature match cannot justify an
IH. A successful call on an empty view distinguishes the early return from
any path that executed the write. An unconditional zero-argument self call
and a pure recursive increment test separate boundaries of the principle.

## Evidence and limits

* `mark_write` derives the write and returned value from the helper's own
  generated rule. `run_result` uses that theorem once and the recursive IH
  once. The branch equations pin the scalar argument and the heap between
  calls. The negative checks reject reusing the child equation at the
  entry heap and obtaining the caller's motive for the helper by assumption.
  The final read uses the last write when the child returns immediately.
* `empty_iff` changes the motive on the same rule. The write requires
  index zero to be in bounds. Conversely the early return succeeds on
  any heap, including one with no such cell. This rules out skipping
  the helper when claiming success on a positive input.
* `spin_no_success` eliminates any putative success by the IH alone.
  It excludes a successful result, without classifying all possible
  failures or providing termination.
* `inc_result` uses `Pure.inc.induct_eval` on `Pure.inc_action`.
  `inc_model` still uses Lean's `Pure.inc.induct`. The author supplies the
  decrease for the pure definition. `inc_overflow` witnesses an actual
  success from 1 to 2 and checks the compiler's one-bit input and output
  predicates. No RAM execution or charge is inferred.
* A final command resolves the unused public name and checks that its
  theorem is absent from the environment. Resolving a name and elaborating
  a proof that uses it exercise different paths.

The generated cases replace a manual split on the caller and the work of
recovering the two call equations and choosing an IH. The author still
chooses the postcondition, proves the helper's effect, uses the heap laws
and proves arithmetic. The reverse implication of `empty_iff` and the
overflow witness construct executions from source equations. Induction
alone consumes success. This client does not exercise loops, scopes,
cross-module realization or resource certificates.

## Validation

The private WSL check used `LEAN_NUM_THREADS=2` and
`flock /tmp/ci107-2 lake env lean -j2 --stdin` in the designated checkout.
An initial attempt to use `decide` on `ValueFits` lacked a decidability
instance. Simplifying the defining predicate exposes the numeric bounds.
The complete client then passed with exit code 0, including both
`fail_if_success` checks and the unused-name check. Private
`#print axioms` queries on the four generated rules, native
`Pure.inc.induct` and all seven client theorems each reported only
`propext`, `Classical.choice` and `Quot.sound`. No shared build was run
by the client author.
