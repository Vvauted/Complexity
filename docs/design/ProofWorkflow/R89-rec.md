# R89 one row frame for a recursive split

The complete `Bridge.lean` proof of `Rep.visit` checked with its original
head, inputs, induction and conclusions. Only the local proofs of
`keep` and `old` changed in private scratch. The common observation is
`Row t`, indexed by the row number and the entire `Stats` payload.

```lean
have preserve : ∀ ⦃q a⦄, ¬ Below (p+p) q → ¬ Below (p+p+1) q →
    Row t e q a → Row t k' q a := by
  intro q payload left right old
  have neL : q ≠ p+p := fun eq => left (eq.symm ▸ Below.root)
  have neR : q ≠ p+p+1 := fun eq => right (eq.symm ▸ Below.root)
  exact fr right (fl left (or' neR (ol neL old)))
have keep : OutsideTree t e k' p := fun _ _ out =>
  preserve (fun z => out (dl.trans z)) (fun z => out (dr.trans z))
have old : Row t k' p (stats x l (h+1)) :=
  preserve (fun z => by have := z.le; omega) (fun z => by have := z.le; omega) row
```

The endpoints are `e → m → n → j → k'`. The first two facts exclude
individual child indices. Inclusive ancestry makes those exclusions
consequences of the two subtree exclusions. The remaining facts already
use those subtrees. `solve_by_elim only` failed at `Row t k' q payload`
with the unspecialized facts. Unfolding `Other` and `OutsideTree` in an
isolated copy did not suffice. Specializing all four implications at
the row, payload and exclusions did work. The full positive case also
passed with `repeat' apply_assumption only [ol, or', fl, fr, left, right, neL, neR, old]`.

Sibling transport remains separate. The right subtree is needed at
`j` before `fr` exists. The updated left subtree starts at `j` and
is inside the excluded region. Keep the two `Rep.frame` applications
with `siblings hp` and their actual endpoints. The final pull must
still contribute its own `Other` fact to the returned outside frame.

## Failure boundary and recommendation

Repeated assumption search overflowed the stack in a file with broken
transitions and again with a fresh unrelated intermediate heap. The
first file included a cycle, so the second rules out attributing both
failures solely to that cycle. Neither counts as a refusal. Fixed
applications independently gave the intended diagnostics.

* The first push supplied `Row t m q a` where the disconnected second
  push required `Row t unrelated q a`.
* Excluding just the right root still left `⊢ ¬Below (p+p+1) q`.
  Applying the first push at its modified index required `p+p ≠ p+p`.
* A read on `e` failed at `m`. Even away from the affected subtree,
  a single successful maximum read did not supply the full input row.

Use the explicit shared implication here. The existing physical
`Heap.PreservesOutside.trans` and `.mono` concern cells, whereas
`Other` and `OutsideTree` transport a whole row proposition. If a
second client warrants a general rule, compose selected implications
at matching states, retaining the same location and payload and taking
the conjunction of their side conditions. Let the caller prove that
the desired region implies those conditions. Avoid unbounded search
and per-representation conversions that repeat the four applications.

Private WSL slot 2 used the exclusive lock, `LEAN_NUM_THREADS=1`,
`lean -j2` and unchanged options. The checked `Rep.visit` reported
only `propext`, `Classical.choice` and `Quot.sound` during the probe.

## Published consumer

Adopted the explicit local `preserve` proof above in `Bridge.lean`.
The complete Windows file matched the tested version. A fresh copy
passed Lean without warnings under the same exclusive slot 2 settings.
`#check Rep.visit` confirmed the original representation, separation,
positivity, index and data bounds and the same visit, depth, final
representation and outside observations. The final `#print axioms`
again reported only `propext`, `Classical.choice` and `Quot.sound`.

The unguarded failures above used the same explicit steps. In particular,
the stale read was `e.read t.mx (p+p) = .ok a.top` where the goal required
`m.read t.mx (p+p) = .ok a.top`. No repeated search or new tactic is
used in the migration. Downstream interval and sequence checks remain
with the coordinated gate.
