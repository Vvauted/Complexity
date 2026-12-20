# R97 — measured returns at an observed Boolean guard

`Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ObservedBranch`
imports only `Measured.ReturnStep`. Its existing `ArenaReturns.branch`
needs both conditional proofs, a common final cursor and
`max (left + 3) (right + 2)`. The general `ArenaMeasured.iteTrue` and
`iteFalse` already follow one actual execution with its compiler charge.
No selected versions for the exact-cursor `ArenaReturns` post were present.

`ArenaReturns.branch_true` and `ArenaReturns.branch_false` take `chosen`
then `body`. The guard is evaluated at `entry.locals`. The selected
child supplies the return, heap execution, readiness and final cursor.
`mono_post` retains the return and cursor equalities and lifts the step
inequality by `Nat.add_le_add_right`. The resulting bounds are
`bound + 3` and `bound + 2`. No unused branch proof, maximum comparison
or extra width assumption is required. Authors still prove the decision
and the chosen child's full measurement at the same entry and cursor.

## Different exits

A private check supplied true and false proofs ending at unrelated
cursors `l` and `r` with prices `x` and `y`. For `g := condition.eval entry.locals`,
ordinary `cases chosen : condition.eval entry.locals` and the two rules
proved a return at `if g = true then l else r` with bound
`if g = true then x + 3 else y + 2`. For more general exits,
`ArenaMeasured.ite` already accepts a postcondition over the final state,
control, cursor and count. Nesting that rule retains each branch's
observations. No additional public rule was needed.

## Validation

The Windows module copied to private WSL scratch passed with pinned
imports under the slot 1 lock, `LEAN_NUM_THREADS=1`, `lean -j2` and
unchanged options. `#check` confirmed both premise orders and charges.
`#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for both. No shared build was run.

The positive check included guarded refusals. A separate unguarded
probe left `case chosen` with `⊢ condition.eval entry.locals = true`
when only the child proof was available. Lean reported type mismatches
for charging `x + 2` on true, charging `y + 1` on false, and claiming
cursor `l + 1` from a child ending at `l`. These checks concern the two
rule conclusions. They make no minimality claim about the child bounds.
