# R71 suffix scan integration

## Decision

Keep `run.induct_unfolding` for both clients. In `WorkDepth.bounds` both nonempty branches now use the same `ram_source_bounds +local simp [core]` after deriving the current read. On a hit the local rule selects the recursive hypothesis and discharges its input at the actual prefix. The miss has no child. The empty branch needs no local selection. The only direct resource import is now `LocalBounds`, which brings in `CallInputs` and `BoundArithmetic`.

The checked cell experiment in `R71-independent.md` paired `seen.read hi` with `Array.getElem?_eq_getElem hi`. Each proof still had to unpack a witness and simplify the optional comparison. The existing `Heap.contents_of_read` starts from a successful read and recovers a view, whereas the scan already has the view and needs the successful read. Keeping `hi : i < values.size` directly serves the optional lookup, the buffer read and the source induction step. No private adapter was added.

## Boundaries and checks

The program, total evaluation proof and all signatures are unchanged. Total evaluation still returns the entry heap independently of prices. The resource proof retains `input values key len`, work `core (run values key len) + 2` and depth `run values key len`. The author still derives the index bound, simplifies the comparison and supplies the read from the current heap.

The earlier R71 independent controls cover a missing child on a hit, a missing comparison or read on a miss, and substitution of a read from the returned heap of a write. Those checks were not repeated.

Copied the Windows module to private WSL `agents/r71-scan` and appended only two axiom queries. With the pinned public imports, exclusive slot 2 lock, `LEAN_NUM_THREADS=1` and `lean -j2`, the full module passed without warnings. The source prefix matched Windows byte for byte. `#print axioms WorkDepth.count_eval` and `#print axioms WorkDepth.bounds` each reported only `propext`, `Classical.choice` and `Quot.sound`. No profiler, shared build or R72 changes were used.
