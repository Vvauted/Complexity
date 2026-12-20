# R57 independent source evaluation

## Experiment

Use the existing views and effect equations in
`Examples/Language/SegmentBeats/Machine/Source.lean`. The first focused
subset contains `Lower.eval`, `Pull.eval` and their arithmetic lemma.
Apply the original top equation once. Keep the mathematical substitutions
and simplify the goal only. Run each focused Lean check in isolated WSL
scratch with the first exclusive lock, shared pinned path,
`LEAN_NUM_THREADS=1` and `lean -j2 Source.lean`. No option changes.

## Stores and branching

In `Lower.eval`, ordinary `simp [source_eval, *]` uses three reads and
two writes, including the intermediate heap `k`. The local equation
`x - (x - cap) = min x cap` is still needed. The same proof succeeds
after reverting and reintroducing `first` after `last`. The order of the
local declarations need not reproduce execution order.

In `Pull.eval`, retain trichotomy and the original branch-specific
simplification of `wm wb wc`. Without `add_diff`, the six reads and first
two stores simplify in each branch. The third store stops on the same
heap and index with these different expressions.

| Comparison | Computed field | Field in `wb` |
| --- | --- | --- |
| `x < y` | `x + (b - x)` | `max x b` |
| `x = y` | `a + (b - a)` | `max a b` |
| `y < x` | `y + (a - y)` | `max y a` |

With `simp [source_eval, add_diff, *]` all three branches close through the
fourth store. The reverse comparison matters. Clearing `ne` after preparing
the write facts and trying `simp (disch := omega) [source_eval, add_diff, *]`
left `gt : y < x` and an `if x < y then … else …` applied to the intermediate
heap. Keep the already proved `ne := not_lt_of_ge gt.le`.

Scratch `fail_if_success` controls removed the count read, the first write
or the final write individually from the lower proof. Each omission
prevented closure. Removing the arithmetic identity still failed with the
arithmetic discharger. Removing `wb` blocked each pull branch. The complete
positive proofs and controls exited 0. Scratch `#print axioms` for both
theorems reported `[propext, Classical.choice, Quot.sound]`.

## Supplied call results

A separate locked check imported the public source module and repeated
the actual `Visit.eval` statement as an anonymous example by induction on
the supplied witness. It did not invoke the finished theorem. After
`rw [Beats.chmin_eq]` the skip case closed by
`simp [source_eval, route_eval, *]`. In the cut case the same simplification
failed with only the update relation. Supplying `update.eval` closed it.

In the split case, keep `unfold middle at ihl ihr` and the local equation
`∀ a : Nat, a.div 2 = a / 2` by reflexivity. Introduce the three helper
equations in reverse order with `join.eval`, `pushR.eval` and `pushL.eval`.
Then `simp [source_eval, route_eval, *]` closes the goal with both recursive
equations from induction. Removing `ihr` prevented closure. The combined
positive and negative test exited 0 without diagnostics. No recursive
unfolding of a smaller call was needed. Naming those helper equations
locally is still work. An explicit list of just the projected equations
is reasonable when those equations are used only once.

## Scope and conclusion

These examples justify ordinary goal-only simplification. The star uses
local propositions as rewrite rules but does not simplify other hypotheses
in place. It is not a filter for relevant effects. Keep the arithmetic
normalization scoped to the selected write facts and the two induction
hypotheses. Use explicit local arguments instead of the star if unrelated
equalities interfere. No simp loop was observed here. These checks do not
establish confluence with arbitrary additional hypotheses. They show no
need for a dedicated effect replay tactic in this consumer. The actual
read, write, branch, helper and recursive evidence remains necessary.
