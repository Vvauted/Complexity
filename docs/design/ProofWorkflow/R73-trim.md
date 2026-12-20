# R73 Two-ended scan with an early return

## Inspection before the API

I inspected `Examples/Language/Trim.lean`, the source `TotalWP` rules
and `RankedLoop`. This is a design review. The proposed calls and
controls below have not yet run in Lean. The coordinator owns the
driver. Trim has no store in the loop body.

## Where ordinary simplification suffices

* In `scan.test`, `simp only [Guard, TotalWP.letPrim_iff, TotalWP.ret_iff]`
  already reduces the guard to a decision. Both outcomes are needed.
  A split proves activity from `lo < hi`, or uses `lo ≤ hi` and the
  failed test to show the covered interval is empty. Keep this split.
* In `width_total`, the two outer bindings and sequence reduce by
  rewriting. The proof applies `(scan xs h a obs).total (start obs)`.
  On normal exit `TotalWP.ret_iff` suffices for the final zero. The
  returned postcondition passes through unchanged. No new loop rule
  or compiler facts are needed.
* In `scan.advance`, the existing `simp only` uses `Body` and the
  `read_iff`, `letPrim_iff`, `ite_iff`, `assign_iff` and `ret_iff`
  rules. It handles lexical scope and assignments already. Each reached
  read still needs a witness and its successful equation. Each split
  produces a Boolean test that the proof converts to a mathematical
  equality or disequality. The first zero path needs no back read.

## Proposed comparison on the body

Retain the original active-state substitution, `lt : lo < hi`,
`top : hi ≤ a.size`, `covered` and the derived bounds
`front : lo < a.size` and `back : hi - 1 < a.size`. The state is
`frame xs h (lo, hi)`. The read hints should be source equations
at this heap, without any generated local indices.

```lean
by_cases left : a[lo] = 0
· source_path using [obs.read front]
  -- Supply the left successor, preservation and decrease.
· by_cases right : a[hi - 1] = 0
  · source_path using [obs.read front, obs.read back]
    -- Supply the right successor, preservation and decrease.
  · source_path using [obs.read front, obs.read back]
    exact ⟨rfl, minimal covered lt top left right⟩
```

Check whether the driver sees the generated `Body` definition directly.
If necessary expose only `Body` before the step. The driver should use
the local comparison facts and stop at the selected postcondition.

| Path | Remaining proof |
| --- | --- |
| Front zero | Exhibit `(lo + 1, hi)`, frame equality, bounds, `strip_left` and `hi - (lo + 1) < hi - lo` |
| Front nonzero, back zero | Exhibit `(lo, hi - 1)`, frame equality, bounds, `strip_right` and `hi - 1 - lo < hi - lo` |
| Both nonzero | Preserve heap `h` and prove `MinimumWidth a (hi - lo)` by `minimal` |

The two-read list occurs twice in this sketch. A second comparison
should try one partial step with both reads, then split the remaining
guard and resume. Record whether hints survive or must be resupplied.
Moving the split to `by_cases` still requires the author to identify the
algorithm's decisions. Prefer the existing proof if a new script merely
repeats the reads and moves the Boolean conversions elsewhere.

## Controls for the later scratch check

1. With both reads and only the front disequality, omit the back
   comparison. Inspect the residual at the second `.ite` before any
   mathematical proof. It should retain the reached state and a single
   undecided test. Failure to prove `minimal` alone would not test this.
2. Supply only the front equation on a path requiring the back read.
   Expect the read at `hi - 1` on `h`. Use an interval of width at
   least two for a wrong-index control. At width one the same cell
   genuinely serves both reads. Conversely the front zero path should
   finish its administrative steps with no back observation.
3. Offer a successful back read at the same index on the heap returned
   by a separate `obs.write_exists`, omitting the entry-heap back read.
   The reached read on `h` must remain open. A successful equation on
   another heap cannot identify the current value.
4. For both nonzero endpoints check the actual returned state in a
   separate body goal with normal postcondition `fun _ => False` and
   returned postcondition `fun v s => s = frame xs h (lo, hi) ∧ v = hi - lo`.
   This distinguishes restored locals from a heap-only result. No new
   guard, rank witness or fallthrough zero belongs to that path.

Inspect blocked goals directly because a tactic can return successfully
after partial progress. Keep the original theorem and its two normal
rank obligations in addition to these checks. The independent measured
proof, machine widths, cursor, prices and launch are outside this source
comparison. Testing a skipped store requires a different existing body.

## First public driver check

With the pinned r73-path-compile module, import
`Complexity.Language.Verification.Path` and keep `scan.advance` through
the declarations of `front` and `back`. The first read advances, but
the following script did not reach the expected postconditions.

```lean
by_cases left : a[lo] = 0
· source_path using [obs.read front]
  -- The old successor witness now expects a State, then a Control.
· source_path using [obs.read front, obs.read back]
  by_cases right : a[hi - 1] = 0 <;> source_path
```

Both resume attempts reported `source_path stopped at Complexity.Language.Stmt.ite`.
The positive branch still had a WP with a Boolean and a read value
in scope. No Windows proof change was made on this result.

## Guard update and independent controls

The two comparisons are `a[lo] = 0` and `a[hi - 1] = 0` from the
front and back loads respectively. The initial failed run did not
establish which comparison the resume reached. In a subsequent cut I
saw the positive target at the successor existential and the negative
target at the second test with `a[hi - 1]` loaded. An exploratory
diagnostic attempted to inspect a statement argument on the existential
and failed. I removed that diagnostic and used ordinary Lean goal checks.

The full Trim module then passed with the following checks
in private scratch. On the nonzero front branch after both reads,
`change TotalWP _ (.ite _ _ _) _ _ _` succeeded. A further
`fail_if_success source_path` confirmed that the unresolved comparison
was a stopping point. Splitting on `a[hi - 1] = 0` let the same
`source_path` command resume in both directions with no hints.

The separate body theorem used the exact return postcondition from
control 4 above. Both endpoints were symbolic and both values were nonzero.

* No initial observation and a back-only observation both failed on the
  first step. The indices were left independent. There was no claim that
  a one-cell interval would need two different equations.
* Supplying the front equation advanced to
  `change TotalWP _ (.read _ _ _) _ _ _`. Repeating it failed there.
  So did `Heap.read_write written` after
  `obtain ⟨other, written, _⟩ := obs.write_exists back 0`. This is the
  right index on a different heap. The separate write is evidence for
  the negative test only.
* Supplying `obs.read back` then let `exact ⟨rfl, rfl⟩` close the
  state and value equalities with the normal continuation set to false.
  Neither the next guard nor the final zero was needed.

## Final migration

The unchanged first script passed on the updated public driver after
the r72-guard-local fix. There was no remaining blocked known comparison
to trace. The only intended stop on the two-read path is the undecided
back test. The public proof imports `Complexity.Language.Verification.Path`
and changes only `scan.advance`. It uses the script above with the
original mathematical witnesses and proofs. No unfolding of `Body`,
conversion from Boolean tests, explicit existential read witnesses,
repeated back-read hints or private adapters are needed.

The front equation is supplied in each front case. Only a nonzero front
needs the back equation. After resumption the proof still uses the
original context for `strip_left`, `strip_right`, both strict decreases
and `minimal`. The guard proof, loop entry, source totality, measured
proof, invocation price and execution statement remain unchanged.

The final private WSL check of the entire module with the independent
early-return control exited 0 under the exclusive slot 2 lock with
`LEAN_NUM_THREADS=1` and `lean -j2`. Each scratch `#print axioms` for
`early`, `scan`, `width_total` and `execute` reported only `propext`,
`Classical.choice` and `Quot.sound`. The Windows file matched the checked
module after excluding the scratch additions and normalizing line endings.
