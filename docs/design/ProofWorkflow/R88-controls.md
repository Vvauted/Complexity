# R88 independent selection controls

## r88-selection

I reused the R87 scratch writer and reader. A successful write at `xs[i]`
on `h` returns `i` and heap `f`. The reader consumes the equation for
that index at `f`. Both source and paired proofs conclude the original
caller contract or its ordered work and depth on the exact same entry.
The matching experiment uses a rigid local relation `P : Nat → Nat → Prop`.
The writer families have these domains, with the observation in front.

```lean
model P written k  -- P a.tail.head k ∧ a = Cells.put_args xs i v ∧ b = h
charge P k         -- P a.tail.head k
```

The source family strengthens the input of the pointwise writer proof.
The resource family restricts the existing uniform writer projections.
The reader still needs the actual returned heap and index. No model
choice is obtained from a desired price or result.

## Reproducible completeness issue

One local `P i k` worked. Adding `P i (id k)` made both paths report
ambiguity even though `id k = k` by reflexivity. The first failing
steps with the hypotheses `written : h.write xs i v = .ok f`,
`ha : P i k`, `hb : P i (id k)` were

```lean
source_path +local calls [get_ok written, model P written]
-- multiple applicable source contracts for Cells.putId, select one with source_path calls
ram_source_calls +local using [get_ok written, put_ok written, reader.property, charge P]
-- multiple applicable resource contracts for Cells.putId, select one with ram_source_calls using
```

The selector compares candidate types structurally. Consider checking
definitionally equal complete contract types among successful candidates
in an isolated metavariable state. Preserve different preconditions,
postconditions and prices even if the proof terms are irrelevant.
No evidence of an unsound accepted proof was observed.

A guarded rerun omitted the local equality hypothesis and checked
`model P written k = model P written (id k)` and
`charge P k = charge P (id k)` by `rfl`. The same diagnostics appeared.
Clearing just the second observation allowed each original tactic to
finish. Repeating an identical family in the list also worked.

## Other controls

* `P i 0` and `P i 1` produced genuine ambiguity for source selection on
  both paths and for resource selection with a fixed writer equation.
  Explicit index zero passed. A source family adding `k = 1` to its
  domain succeeded with both observations, even with zero offered first.
* Adding the ordinary exact writer equation alongside the applicable
  source family produced multiple applicable source contracts. Their
  predicates differ, so the ordered fallback is appropriate.
* A natural parameter occurring only in a postcondition or only in
  the cost produced `cannot determine the source parameters` or
  `cannot determine the resource parameters`. Neither the goal price
  nor an unrelated observation was used to supply it.
* An unapplied proof binder produced `apply the contract to its proof
  arguments before listing it`. A family with its implicit program
  exposed via `@` required a fixed program and callee. Applying it to
  another program over the same signatures produced no matching contract.
  The foreign families have an impossible domain so that they are honest
  total and resource theorems over arbitrary programs. The reported
  failures were at collection or program filtering, before domain checking.
* In each mode an outer existential kept its data witness open while
  its body introduced `P i ?key`. The candidate family could not determine
  its parameter. The ordinary contracts then succeeded and the untouched
  witness goal was solved separately with `exact 7`.

## Validation

Isolated WSL slot 1 used the pinned public path, exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2`. Private rejection checks required
the attempted tactic to fail, printed the exception, restored the goal
and completed it with a passing alternative. The resulting unused-tactic
warnings reflect the restored proof state. The initial exploratory
metavariable probe also had a redundant final tactic, removed for the
separate witness check. I inspected the actual diagnostics. No timeout
was accepted. Successful source, paired, refusal and recovery declarations
reported only `propext`, `Classical.choice` and `Quot.sound` through
`#print axioms`. No public Lean edits.

## Recheck on r88-names

The original completeness issue is fixed. Both writer proofs passed
with the two observations `P i k` and `P i (id k)` in scope simultaneously,
without an explicit equality, clearing an observation or choosing the
specialization by hand. The previous guards also passed. The two
distinct indices zero and one remained ambiguous, including for resource
selection with an ordinary writer specification. Adding the input
constraint `k = 1` disambiguated them. Unknown parameters, unfixed
tables, proof binders and enclosing data witnesses retained the original
refusal behavior.

For scalar coordinates introduced as `k j : Nat`, source selection
worked with `j = k` and `P i j`, and paired selection worked with
`k = j` and `P i j`. For a reader family requiring `R i heap index`
after a write from `h` to `f`, both paths selected the current fact
`R i f 1` in the presence of `R i h 0`. Clearing only the former gave
`cannot determine the source parameters at Cells.readBackId, supply the instantiated contract`
in each mode. The earlier fact did not supply a frame.

### Same domain, different conclusions

With the input fixed, I explicitly supplied two specifications differing
only in a postcondition conjunct `k ≤ k`, or two resource proofs differing
only in the addition of `k` to writer work or nesting. Specializing each
pair at `k` and `id k` succeeded. Substituting zero and one instead produced
`multiple applicable source contracts for Cells.putId` on both paths or
`multiple applicable resource contracts for Cells.putId` for each price
component. The postcondition variants are logically equivalent but their
types at zero and one are definitionally distinct.

A scratch target ending in `(ordered written).work + k` failed before
selection because `FunctionWorkDepth.of_stmt` expects work ending in
`+ 2`. Commuting the addition let selection succeed, but
`ram_bound [ordered]` then failed on the final comparison. The passing
check used the ordered budget with that same increased writer price,
closed the local comparisons by reflexivity and separately proved
`(charged k written).work = (ordered written).work + k` by simplifying
`callCost` and `Ram.LocalCompiler.Function.callSteps_eq` and using
`omega`. This comparison is independent of candidate selection.

Both final checks passed under the original locked slot 1 settings.
I inspected the actual rejections. No timeouts occurred. The scratch
refusal wrapper again produced unused-tactic warnings. Successful
`#print axioms` reports, including the separate price equality, contained
only `propext`, `Classical.choice` and `Quot.sound`.
