# R109 · Guide to successful source induction

## Design

The [manual page](../../ComplexityDocs/Verification/SourceInduction.lean)
uses only `Complexity.Language.Syntax`. Its inline counter increments a cell
as recursive calls return and sums the new values. Zero returns without
touching the heap. The program deliberately calls the helper after the
self call so a proof needs the recursive call's output heap.

The page author owns this example and its locked stdin check. The
coordinator owns the index, frontend, clean builds and cross-module checks.

## What the author supplies

The helper contract relates its return to a read at entry and a read
after its write. The first recursive motive describes the final cell.
The second describes the sum. In the second proof `ih` gives a smaller
sum. Applying `counter_after` to the generated child equation recovers
the missing cell fact at `mid`. A negative check rejects feeding the
helper the read from `h`. The author writes no call tree, heap adapter
or local-variable projections.

The zero example checks success for an arbitrary handle without requiring
a read. Positive inputs still need a legal cell and a separate descent
argument to establish success. The page points to
[PeakInduction](../../../Examples/Language/PeakInduction.lean) for that
step and for reuse of child facts in a measured motive. Work, depth,
interval legality, word ranges and launch memory remain explicit there.

## Verification

The initial probe resolved both generated principles without temporary
aliases. It left a natural subtraction in the sum proof. Simplifying
with `Nat.add_sub_cancel` discharges that obligation.

The full manual file passed with exit code 0 and no Lean diagnostics
under WSL in `~/complexity-loop-night` with `LEAN_NUM_THREADS=2` and
`flock /tmp/ci107-1 lake env lean -j2 --stdin`. This checks both motives,
the stale read rejection and the zero case. The page has one import
and no local name registration. Index integration and the documentation
build remain with the coordinator.
