# R103 Recorded splay access charges

**Both public proofs passed.** The build with
`Finset.transfer_step_mul_le` and instantiated local cost types checked
the original statements in `Examples/Language/Splay/Complete/AccessCost.lean`.
Only their proof bodies changed. The existing imports already provide
the tactic. No changes to `Sequence`, `Trace`, launch conditions, query
family, compiler constants or proof limits were needed.

## Inputs and design

Use `SplayRunHistory` from `Examples.Language.Splay.Sequence` without
changing the history or its source evidence. For `i < count`, write
`K` for `splayInstructionFactor`, `dᵢ` for
`searchDepth key (queries i) (history.trees i)`, and `Φᵢ` for
`potential (history.trees i)`. Let `Δᵢ` be the rank of this tree minus
the rank of `searchFocus key (queries i) (history.trees i)`.

* `history.instruction_bound i hi` bounds the actual natural step count
  of the halted invocation by `K * (dᵢ + 1)`.
* `(history.trace i hi).access` proves
  `(dᵢ : ℝ) + Φᵢ₊₁ - Φᵢ ≤ 3 * Δᵢ + 1`. This uses real subtraction.
  The mathematical rotation count is exactly the search depth in the
  measured premise, including on a miss.
* The public charge is `K * (3 * Δᵢ + 2)` over the reals. One unit
  comes from the local lemma and the other from the measured allowance.
  The old and new potentials both retain their factor `K`.

## Author obligations

Previously the individual proof cast the cost, scaled the access lemma
by a nonnegative natural factor, and used `linarith`. The prefix supplied
the cost, charge and potential functions to
`Finset.sum_range_add_potential_le` and restricted every index using
`hi.trans_le hm`. The checked replacements are

```lean
amortized_bound using (history.instruction_bound i hi) with (history.trace i hi).access
```

and

```lean
rw [← congrArg potential history.initial_tree]
amortized_bound using history.instruction_bound with
  (fun i hi => (history.trace i hi).access) through hm
```

The author still supplies the history, matching execution and rotation
proofs, the index or prefix bound and the initial-tree equality.
The metric and focus-sensitive access inequality come from the original
rotation proof. The measured instruction bound comes from the same
recorded invocation. No new ordering or successful-search condition is
assumed. The tactic checks the common unit, scales and casts the local
inequality, verifies adjacent credits and matches both endpoints. Both
sums still range over `Finset.range m` and retain the actual final credit
at `history.trees m`. No auxiliary proof moved into a private adapter.

## Earlier driver diagnostics

The syntax parsed without extra parentheses. The first single-step
attempt reported `maximum recursion depth has been reached` at
`AccessCost.lean:60:2`. The first prefix attempt failed earlier at
`rw [← history.initial_tree]` with `motive is not type correct`.
Abstracting `initialTree` changes the hidden tree index in
`history.steps`. Rewriting only `potential initialTree` using
`congrArg` kept the history well typed. The prefix then encountered
the same recursion limit. Parenthesizing the credit term did not help.

**Reduced transparency build.** Both targets reported
`maximum recursion depth has been reached` at the tactic (61:2, 72:2)
with the same complete private trace.

```text
[Complexity.amortized] reading the cost and potential lemmas
[Complexity.amortized] transferring local inequalities
[Complexity.amortized] converting the local credit inequality
[Complexity.amortized] matching measured and amortized units
```

The first goal is the original single access at `i`.

```lean
(history.steps i : ℝ) + (splayInstructionFactor : ℝ) * potential (history.trees (i + 1)) ≤
  (splayInstructionFactor : ℝ) *
    (3 * (rank (history.trees i) - rank (searchFocus key (queries i) (history.trees i))) + 2) +
  (splayInstructionFactor : ℝ) * potential (history.trees i)
```

An explicit `Finset.transfer_step_le (α := ℝ)` with
`(units := searchDepth key (queries i) (history.trees i))`,
`(K := splayInstructionFactor) (c := 1) (b := 0)` hit the recursion
limit precisely at the cost argument `(history.instruction_bound i hi)`.
Even a goal with the exact unsimplified real charge failed. Adding
zero explicitly to the cost with
`Nat.le_trans (history.instruction_bound i hi) (Nat.le_add_right _ 0)`
made that same transfer check. The original goal then closed with
`simpa only [Nat.cast_zero, Nat.cast_one, add_zero, add_assoc, one_add_one_eq_two] using moved`.
That private theorem used only the three standard axioms. A separate
diagnostic with a locally inferred cost reported
`expected one measured cost inequality`. A temporary theorem name
`prefix` was rejected as syntax. Neither experiment is used in the
production proof. The product-specific rule avoids asking Lean to
reduce the compiled scale while matching an extra zero.

## Private rejection checks

All ten altered cases were checked directly on the final driver.
They failed on the indicated mathematical inputs without resource errors.

* Changing the combined `+ 2` to `+ 1` was rejected for both a single
  access and a prefix. The inferred charge showed `+ 1 + ↑1`.
* Under `i + 1 < count`, pairing the measured cost at `i` with the
  access lemma at `i + 1` failed at the search-depth argument to
  `Finset.transfer_step_mul_le`. Both calls were in range.
* Asking for `history.steps (i + 1)` using evidence for `i`, replacing
  the outgoing tree by `history.trees i`, or changing only the selected
  query to `queries (i - 1)` each failed the endpoint or charge check.
* A prefix ending at `history.trees (m - 1)` or starting from the
  potential of `history.trees m` failed to match the transferred sum.
  Giving `count + 1 ≤ count + 1` for a longer prefix was rejected
  because the upper endpoint must be the recorded `count`.
* A valid weaker local inequality derived using `potential_nonneg`
  replaced the outgoing potential by zero. The tactic explicitly
  rejected `↑splayInstructionFactor * 0` as the next incoming credit
  `(fun i => ↑splayInstructionFactor * potential (history.trees i)) i.succ`.

## Validation

In isolated WSL slot 2 the full candidate passed with the requested
private `trace.Complexity.amortized` diagnostic. Both proofs reached the
two arithmetic endpoint checks. The prefix also checked adjacency.
A fresh copy of the edited file passed with an empty prefix using
`through (Nat.zero_le count)` and a full-history test without
`through`. Every check used the pinned public imports, the exclusive
second lock, `LEAN_NUM_THREADS=1` and `lean -j2`.

`#print axioms` on `steps_add_potential_le_of_focus`,
`sum_steps_add_potential_le_of_focus`, `steps_le_linear` and
`steps_le_of_repeat_hit` reported only `propext`, `Classical.choice`
and `Quot.sound`. No diagnostic option or control was added to the
public module.
