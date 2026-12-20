# R40 transfer through shifted views

## Design

Write a bounded code via a tail view, then stamp an unrestricted value
via its parent row. Read the code from the row. The views share an object.
The earlier hit needs `(row.offset + 2) + i = row.offset + (i + 2)`.
The later miss needs `row.offset + j ≠ row.offset + (i + 2)` from `j ≤ i`.
Neither location fact is supplied directly. Of the two stored values,
only the code has a supplied bound.
No entry-heap invariant is needed because the first write hits.

`retry` delays the gap behind a function, checks that unaided search fails,
then exposes it and retries on the same goal with a sibling pending.
The last two probes ask for a strict bound without adequate evidence and
prove its negation directly from the heap API. They do not invoke either
positive theorem. In `overwrite` even the first write is irrelevant.

## Frozen client

Extract the block from the library root with the selected driver already
compiled in the pinned cache. For a separate negative run insert
`sed '/^theorem recover/,/^#print axioms retry/d' |` before `flock`.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
sed -n '/^import Complexity/,/^end OffsetTransfer/p' docs/design/ProofWorkflow/R40-transfer.md |
  flock "$HOME/.complexity-loop-build.lock" lean -j2 --stdin
```

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadBound

open Complexity.Language

namespace OffsetTransfer

variable {start middle finish : Heap} {row tail : Buffer .nat}
  {i j code raw v limit : Nat}
  (obj : tail.object = row.object)
  (shift : tail.offset = row.offset + 2)
  (safe : code < limit)
  (put : start.write tail i code = .ok middle)
  (stamp : middle.write row j raw = .ok finish)
  (fetch : finish.read row (i + 2) = .ok v)

include obj shift safe put stamp fetch

theorem recover (left : j ≤ i) : v < limit := by
  read_bound

#print axioms recover

theorem retry (gap : Unit → j ≤ i) : v < limit ∧ code < limit := by
  constructor
  · fail_if_success read_bound
    have left := gap ()
    read_bound
  · exact safe

#print axioms retry

omit safe in
theorem missingRange (left : j ≤ i) (bad : limit ≤ code) : ¬ v < limit := by
  fail_if_success (have small : v < limit := by read_bound)
  have prior := Heap.read_before_of_miss stamp fetch
    (.inr (.inr (by simp only [Ne, Prod.mk.injEq]; omega)))
  have eq : v = code := Heap.read_after_hit put prior
    (Prod.ext obj (by change tail.offset + i = row.offset + (i + 2); omega))
  rw [eq]
  exact Nat.not_lt_of_ge bad

#print axioms missingRange

omit obj shift safe put in
theorem overwrite (atCell : j = i + 2) (bad : limit ≤ raw) : ¬ v < limit := by
  fail_if_success (have small : v < limit := by read_bound)
  rw [Heap.read_after_hit stamp fetch (by rw [atCell])]
  exact Nat.not_lt_of_ge bad

#print axioms overwrite

end OffsetTransfer
```

## Results

The released driver failed both positives on their first run. Adding the
independent negative checks reproduced both failures unchanged (exit 1).
The complete old run reported

```text
<stdin>:18:8: error: (kernel) unknown constant 'OffsetTransfer.recover._proof_1_1'
'OffsetTransfer.recover' depends on axioms: [propext, OffsetTransfer.recover, Quot.sound]
<stdin>:23:8: error: (kernel) unknown constant 'OffsetTransfer.retry._proof_1_1'
'OffsetTransfer.retry' depends on axioms: [propext, OffsetTransfer.retry, Quot.sound]
'OffsetTransfer.missingRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'OffsetTransfer.overwrite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The self references after kernel errors are failed declarations. Neither
counts as a proof. In the same assigned WSL scratch, after synchronizing
only the frozen public driver, I ran the following under the same exports
and repeated the full client from the unchanged scratch copy.

```sh
driver=Complexity/Computability/Ram/Compiler/Language/Arena/ReadBound
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o ".lake/build/lib/lean/$driver.olean" "$driver.lean"
```

Both commands exited 0. All three `fail_if_success` checks held.

```text
'OffsetTransfer.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'OffsetTransfer.retry' depends on axioms: [propext, Classical.choice, Quot.sound]
'OffsetTransfer.missingRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'OffsetTransfer.overwrite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Author impact and limits

The public tactic call is unchanged. It now delivers kernel-accepted
proofs here without manual transport through `middle`, pair equalities,
or a private adapter. The manual negative proof shows the location work
directly. Authors still establish successful operations at the connected
heaps, object identity, the offset relation, the gap and the code range.
This checks conditional read bounds only. It establishes neither access
success nor RAM word width. The two arithmetic steps occur together, so
the diagnostic alone cannot isolate which step lost a declaration.
Next, split the history into single-edge controls to distinguish hit and
miss behavior if a failure recurs.
