# R100 source inversion rules

## Interface

Import `Complexity.Language.Verification.Invocation`. Each theorem in
`Complexity.Language.TotalWP` has just one explicit argument, the proof
`h`. I checked the full signatures with `#check @…`.

* `of_eval_at` takes a successful `Program.eval` equation at the exact
  argument environment and heap. Its body WP requires a return with that
  value and final heap. The existing `FunctionTotal.of_eval_at` instead
  constructs a singleton-domain function contract. The new direction uses
  `Program.eval_eq_ok_iff.mp` directly.
* `call_success` exposes the successful child equation and the continuation
  WP. The equation uses `args.eval entry.locals` and `entry.heap`.
  `Exec.callReturn` supplies both witnesses. The continuation starts with
  the child value, caller locals and child heap. Both successful exit
  predicates project the lexical tail. Fault and fallthrough cases contradict
  the call WP. The child implementation stays opaque.
* `branch_outcome` splits `TotalWP.ite_iff` to keep the observed Boolean
  equation with the selected branch. A first attempt with unrestricted
  `simpa [test]` unfolded `Atom.eval` into a match before the equation
  applied. Splitting the existing conditional avoids that reduction.

Only `Eval.Basic` and `Verification` are imported. A caller can now start
with a successful equation and extract a child without another totality
proof or a hand-built execution history. No source rule here establishes
a machine charge, word fit, capacity or launch.

## Private checks

I copied the saved module into private WSL scratch and checked it under
the exclusive slot 1 lock with `LEAN_NUM_THREADS=1 lake env lean -j2`.
The final checks passed without changing options.

* Raw `#check_failure` cases rejected an error result where `.ok` was
  required, different arguments, replacing the final heap with the initial
  heap, and resuming the continuation at `State.cons value entry`.
* An unconditional proof of the true branch failed with a disjunction
  where the single WP was expected. The observed false guard selected
  the other branch successfully.
* A finite child error contradicts the extracted successful equation.
  A child that falls through contradicts the returned execution by
  determinism. A separate proof showed that an early return can still
  satisfy the sequence WP when the skipped call would fault at entry.

`#print axioms` reported `propext` and `Quot.sound` for `branch_outcome`
and false-guard selection. The evaluation and call rules and the remaining
checked proofs also used `Classical.choice`.

## Known guards

The existing `TotalWP.ite_true` and `TotalWP.ite_false` construct the
conditional from a branch proof. The new `TotalWP.branch_on_true` and
`TotalWP.branch_on_false` recover the selected branch directly by rewriting
`ite_iff` with the guard equation. Only `h` and `chosen` are explicit,
in that order.

The slot 1 scratch check passed. Both applications returned the expected
WP with the original entry and postconditions. Raw negative checks rejected
the opposite Boolean in both directions and a guard evaluated at
`other.locals` instead of `entry.locals`. Both `#print axioms` results
contained only `propext` and `Quot.sound`.
