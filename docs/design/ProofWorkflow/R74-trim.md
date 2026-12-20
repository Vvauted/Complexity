# R74 Indexed reads in the two-ended and suffix scans

## Source proof

In `Trim.scan.advance` the existing substitution identifies the current
state with `frame xs h (lo, hi)`. The author still proves the front and
back ranges from `lo < hi` and `hi ≤ a.size`. The comparison facts use
these bounds to index the array. With `obs : xs.Contents h a` in scope
both branches now start with `source_path +reads`.

* On a zero front the pass reaches the left assignment without asking
  for a back observation.
* On a nonzero front it follows the subtraction and second load, then
  stops at the unresolved back test. The existing
  `by_cases right : a[hi - 1] = 0 <;> source_path` resumes both paths.

The caller still proves both covering invariants, strict decreases and
minimality on return. Neither a list of instantiated reads nor a private
adapter was needed. There is no change to the measured or launch proofs.

## Structural resource proofs

I removed `have read := seen.read hi` from `WorkDepth.bounds` and the
guide's independent `scan`. The entry predicate still gives the actual
contents and prefix fit. The author keeps `hi : i < values.size` and
normalizes the optional lookup in the mathematical comparison. The
generated read at `i.succ - 1` is identified from this evidence.
The existing `+local` selects the recursive hypothesis on a hit.
The explicit `seen.read hi` in `count_eval` remains useful to ordinary
source evaluation simplification.

With `trace.Complexity.sourceGuard` scoped to each resource theorem in
scratch, both runs reported only local decisions. In traversal order
the Boolean results were as follows.

| Case | Work tests | Depth tests |
| --- | --- | --- |
| Empty | true | true |
| Hit | false, true | false, true |
| Miss | false, false | false, false |

No general guard solver fallback appeared. Both the original price and
the guide's compiler-derived allowance retained their original depths.
Prefer an explicit read if a proof already names its result. In the
contents path the resource decision needs an available bound. It does
not ask arithmetic to discover one.

## Independent rejection checks

The private early-return proof used arbitrary endpoints, a false normal
postcondition and exact frame and result equalities. Each negative tried
the first source step. Removing the front comparison and its bound
left the first index unproved. Removing the entry observation while
retaining contents of a different view on the same heap failed too.
After `obs.write_exists front 0`, the updated contents on the returned
heap could not replace the entry observation. Plain `source_path`
without read equations failed. With just the correct observation and
endpoint facts, `source_path +reads` followed by `exact ⟨rfl, rfl⟩`
proved the early return.

For the resource control I used the miss, where no recursive hypothesis
can cover an undecided call. I removed `seen` while keeping both the
mathematical comparison and the index bound. The full step failed even
with an actual write at that index, contents at its returned heap and
a separate index bound for the updated array. Removing that extra
evidence also failed. Restoring the correct observation closed the step.
These are checks of heap identity in read selection. Neither scan
performs the control write.

## Validation

All three full modules and the separate resource control passed against
the pinned r74-indexed modules in private WSL slot 2. Each check used
the exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. The only warning
was the scratch wrong-view parameter used solely for negative checks.
Scratch `#print axioms` for `count_eval`, `bounds`, the guide's `scan`,
Trim's `scan`, `width_total`, `execute`, `early` and `stopCheck` reported
only `propext`, `Classical.choice` and `Quot.sound`. Comparing the Windows
proofs with the checks after excluding private controls, diagnostics
and axiom commands showed only the guide's explanatory prose change.
No settings or shared build artifacts changed.
