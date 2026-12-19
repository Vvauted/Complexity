# R26 independent holdout · interleaved samples

The independent author owns the client and replay only. Before loading the
frozen tactic, fix three read judgments and four rejection probes. A line
interleaves even samples and odd tags. A flush may change a tail beginning
at or beyond the first n pairs, possibly on the same object. The tag may
belong to any pair. The third reader uses a separate window at the same
absolute sample address. No whole-array observation is supplied.

## Manual baseline

```lean
import Complexity.Language.Heap.FrameRead
import Complexity.Language.Heap.Automation

open Complexity.Language
namespace Interleaved

variable {a b c d : Heap} {line tail window : Buffer .nat}
  {i j k n v tag : Nat}

structure Batch (a b c d : Heap) (line tail : Buffer .nat)
    (i j v tag : Nat) : Prop where
  mark : c.write line (2*j+1) tag = .ok d
  sample : a.write line (2*i) v = .ok b
  flush : tail.PreservesOutside b c

theorem oldManual
    (mark : c.write line (2*j+1) tag = .ok d)
    (before : b.read line (2*i) = .ok v)
    (flush : tail.PreservesOutside b c)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) :
    d.read line (2*i) = .ok v := by
  refine (Heap.read_write_of_ne_cell mark rfl ?_).trans ?_
  · omega
  exact flush.read_of_miss before (.inr (.inl (by omega)))

theorem freshManual
    (batch : Batch a b c d line tail i j v tag)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) :
    d.read line (2*i) = .ok v := by
  exact oldManual batch.mark (Heap.read_write batch.sample) batch.flush cut inside

theorem windowManual
    (batch : Batch a b c d line tail i j v tag)
    (valid : window.Valid a) (fits : k < window.length)
    (same : line.object = window.object)
    (addr : line.offset + 2*i = window.offset + k)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) :
    d.read window k = .ok v := by
  refine (Heap.read_write_of_ne_cell batch.mark same ?_).trans ?_
  · omega
  exact Buffer.PreservesOutside.read_of_miss batch.flush
    (Heap.read_write_alias batch.sample valid same fits addr) (.inr (.inl (by omega)))

#print axioms oldManual
#print axioms freshManual
#print axioms windowManual
```

## Direct replay

```lean
theorem oldAuto
    (mark : c.write line (2*j+1) tag = .ok d)
    (before : b.read line (2*i) = .ok v)
    (flush : tail.PreservesOutside b c)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) :
    d.read line (2*i) = .ok v := by
  heap_frame

theorem freshAuto
    (batch : Batch a b c d line tail i j v tag)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) :
    d.read line (2*i) = .ok v := by
  heap_frame using [batch]

theorem windowAuto
    (batch : Batch a b c d line tail i j v tag)
    (valid : window.Valid a) (fits : k < window.length)
    (same : line.object = window.object)
    (addr : line.offset + 2*i = window.offset + k)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) :
    d.read window k = .ok v := by
  heap_frame using [batch]

#print axioms oldAuto
#print axioms freshAuto
#print axioms windowAuto
```

## Missing evidence

```lean
example (mark : c.write line (2*j+1) tag = .ok d)
    (before : b.read line (2*i) = .ok v)
    (flush : tail.PreservesOutside b c) : True := by
  fail_if_success
    have : d.read line (2*i) = .ok v := by heap_frame
  trivial

example (mark : c.write line (2*j+1) tag = .ok d)
    (before : b.read line (2*i) = .ok v)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) : True := by
  fail_if_success
    have : d.read line (2*i) = .ok v := by heap_frame
  trivial

example (batch : Batch a b c d line tail i j v tag)
    (valid : window.Valid a) (same : line.object = window.object)
    (addr : line.offset + 2*i = window.offset + k)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) : True := by
  fail_if_success
    have : d.read window k = .ok v := by heap_frame using [batch]
  trivial

example (batch : Batch a b c d line tail i j v tag)
    (cut : line.offset + 2*n ≤ tail.offset) (inside : i < n) : True := by
  fail_if_success
    have : d.read line (2*i) = .ok (v+1) := by heap_frame using [batch]
  trivial

end Interleaved
```

## Protocol and baseline

Concatenate the three Lean blocks verbatim as Replay.lean. For Manual.lean
take only the first and close the namespace with `end Interleaved`.
In the assigned private WSL cache, use the pinned Lake environment's
LEAN_PATH, LEAN_NUM_THREADS=1 and direct `lean -j2` under the shared lock.
Manual.lean ran before replacing any object. For each replay copy only
`Complexity/Language/Heap/Automation.olean` from the indicated driver
into the matching private build directory while holding that lock.

Manual baseline 3/3, exit 0. Each manual declaration printed exactly
`[propext, Classical.choice, Quot.sound]`. During manual drafting,
`batch.flush.read_of_miss` triggered an invalid field error on a function.
The explicit theorem application above fixed that elaboration error before
either replay. The failed draft's window proof had an error recovery axiom
and is excluded. The direct tasks were fixed before loading either object.

### B (driver26)

Exit 0. Direct 3/3 (`oldAuto`, `freshAuto`, `windowAuto`), manual 3/3,
negative guards 4/4. All six named declarations printed exactly
`[propext, Classical.choice, Quot.sound]`. Only 16 unused-variable
warnings in the four negative examples, whose final proofs are trivial.

### C (driver26c)

One full run on the same Replay.lean left in place after B. Exit 0.
Direct 3/3 (`oldAuto`, `freshAuto`, `windowAuto`), manual 3/3, negative
guards 4/4. All six named declarations printed exactly
`[propext, Classical.choice, Quot.sound]`. The same 16 unused-variable
warnings occurred only in the negative examples. No observed difference
on these judgments.

## Interpretation

In order, the guards omit the tail cutoff and index restriction (the flush
could overwrite the sample), omit the b-to-c frame (the heaps are
unconnected), omit the window bound (even an empty window can share a
starting address), and demand the successor of the actual sample.
`fail_if_success` checks failure to prove each read, without identifying
the tactic's internal reason or proving a universal impossibility result.

The manual bodies use nine nonblank proof lines including reuse of
`oldManual`. Three single tactic invocations replace them. Plain
`heap_frame` threads the old observation. `heap_frame using [batch]`
also recovers a new sample through either handle. This removes explicit
projections, transitivity, read-back lemma choice and the parity and
cutoff arithmetic. Batch is the same three-field input contract on both
sides. There is no private transport lemma in the direct path.

Authors still establish the successful writes, intervening frame, cutoff
and sample range, and for the window its validity, bound, object and
address equations. The old-read variant needs its source observation.
This checks successful source reads only. It does not extract effects
from program execution, establish resource bounds or measure search time.
A future independent client could test error observations through misses
and distinguish a missing frame from a missing index bound in diagnostics.
