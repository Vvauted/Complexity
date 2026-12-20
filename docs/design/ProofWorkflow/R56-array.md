# R56. Recursive prefix work and a shared charge

## Design

Keep `Trailing.count`, its budget-free evaluation, the exact domain of
`bounds`, the compiler call charge and the independent internal depth.
The experiment concerns the final resource comparisons and input plumbing.
Use two independently chosen arrays and keys in scratch to test progress
with the factor on the other side. Only the existing prefix proof belongs
in the example module.

## Existing interface

Removing only `Nat.add_mul` from the matching branch left one `budget`
goal after `ram_call_input`. The compiler expression charges the outer
comparison, subtraction, read, inner comparison, recursive call at
`core (run values key i) + 2`, increment, return and branch dispatch.
The target is `core (run values key i + 1)`. Neither the recursive
precondition nor the depth comparison needed an arithmetic hint.

- Omitting just the entry simplification left projected arguments in
  `hk` and `hn`, so `subst target n` failed. Using
  `rintro heap ⟨rfl, rfl, seen, fits⟩` directly succeeded in all branches.
- `guard` is unnecessary in the arithmetic hint lists. The structural
  pass still needs the comparison in source coordinates. Omitting either
  the simplification of the optional lookup at `guard` or the successful
  read from `seen.read hi` left `yesCost`, `yesDepth`, `budget` and
  `capacity` on a mismatch. The actual key comparison rules out that call.
- Omitting the `core` hint at either stopping branch left an inequality
  against `core 0`. The definition is the author's choice of potential.

## Independent calculation

Write `C` for `callCost program countId 0 + 36`, `a` for
`run values key len` and `b` for `run ys other m`. The scratch goal is

```text
C * a + 29 + 2 + (C * b + 29 + 2) ≤ C * (len + m) + 2 * (29 + 2)
```

This compares the two separate body allowances with a common allowance
for their combined prefix lengths. It makes no claim about a wrapper or
the cost of launching two calls. Induction using `run.induct_unfolding`
and `omega` proves each run fits its own prefix. The original `ram_bound`
treated the three products as independent. Two applications of
`Nat.mul_le_mul_left C` and `ram_bound [Nat.mul_add]` closed the goal.
The earlier interface passed the complete scratch file with that explicit
proof, the entry simplification above and the original distributivity hint.

## Public arithmetic pass

The recursive example now uses `ram_source_bounds using [ih] simp [core]`
followed by `ram_call_input`. Both stopping cases use
`ram_source_bounds simp [core]`. The new pass closed the actual work
comparison without `Nat.add_mul`. The entry pattern above replaced
the environment rewrites and substitution. The lookup bound, guard
simplification, read and recursive input check remain. No changes to
the program, evaluation theorem, resource statement or coefficients.

The first public version exposed a distinction in the independent test.
With two introduced inequalities the calculation closes by `ram_bound`
alone. With the same facts obtained by `have` from the two prefix
inductions it fails, even for a single symbolic charge. The smaller
reproducer in scratch used the checked lemma `runs_fit` above.

```lean
example (charge : Nat) : charge * run values key len ≤ charge * len := by
  have progress := runs_fit values key len
  ram_bound
```

An explicit type annotation on `have` had the same failure. Making
`progress : run values key len ≤ len` a theorem parameter instead worked.
The local declaration type contained assigned metavariables. A focused
inspection printed `raw metavariables true, instantiated false, fact run
values key len ≤ len`. Filtering on `decl.type.hasExprMVar` before
`instantiateMVars` skips this usable inequality. Check for remaining
metavariables after instantiation. No such filter was changed in the
consumer. An initial scratch diagnostic used an invalid expression index.
The successful recheck inspected only the local declaration.

With introduced progress facts, `fail_if_success` rejected clearing
the second run bound and reducing the combined fixed allowance by one.
The strict variant used `a < len + 1` for
`core a + C ≤ core (len + 1)`. It rejected missing progress and
the smaller `core len` allowance. These are arithmetic checks only.
The independent induction supplies the run inequalities, and the
public recursion has no new progress premise.

Validation used the pinned public WSL environment in
`~/complexity-loop-night/agents/r56-array`, `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-second.lock" lean -j2 Examples/Language/WorkDepth.lean`.
The final diagnostic run passed with an unused-tactic warning for the
logging command. `#print axioms` on `WorkDepth.count_eval`, `WorkDepth.bounds`
and the private two-prefix calculation listed only `propext`,
`Classical.choice` and `Quot.sound`. No heartbeat settings were changed.

## Recheck after local fact instantiation

With the published `r56-mvars` update the original two-prefix calculation
passed with `have left := runs_fit values key len`, `have right := runs_fit
ys other m` and bare `ram_bound`. The strict case derived its local
`run values key len < len + 1` by `Nat.lt_succ_of_le` and closed with
`ram_bound [core]`. Neither control needed a new parameter or an explicit
scaled inequality. Dropping the relevant progress fact failed in each.
Removing one instruction from the combined allowance or omitting the
next unit in the strict case also failed as required.
The same locked scratch command exited successfully without warnings.
`#print axioms` on `count_eval`, `bounds`, `two_prefixes` and
`next_prefix` reported only `propext`, `Classical.choice` and `Quot.sound`.
