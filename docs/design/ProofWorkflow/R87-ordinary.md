# R87 ordinary contracts on alternating traversals

## Positive path

The existing `adjust` program calls the same imported traversal on
`xs` with cap `p`, on `ys` with cap `q`, then on `xs` with cap `q`.
It returns `ys`. In `adjustTotal` the original input predicate, result,
final contents, imports and mathematical proof are unchanged. The
successful call list is deliberately in reverse order.

```lean
source_path +local calls [boundedMap_total_frame (updated p a), boundedMap_total_frame b,
  boundedMap_total_frame a] via imports.Implementation.embedding
```

These are ordinary quantified total contracts. There is no pointwise
evaluation equation, local adapter or initial execution log. The
selection uses the reached input, including the actual heap. On the
first call only the left input with contents `a` is established.
The first frame preserves `b` on the right. The second frame preserves
`updated p a` on the left. The third visit therefore needs the left
snapshot after the first pass. The final proof still returns the actual
right handle, takes the left contents from the last postcondition and
uses `buffer_frame` for the right observation.

The author still chooses the candidate specifications and the import
embedding, supplies separation and identifies the first cap. Selection
does not infer the intended frame from the goal, choose the strongest
postcondition or use a price to disambiguate. When two applicable
contracts differ, the ordered `source_path calls` interface remains
available. A single supplied contract must still prove its input.
The budget, price calculation and existing repeated-input checks
were left intact.

## Refusals

First the reordered positive path passed in a private copy of the
complete module. Three independent attempts then used the actual
`adjustTotal` goal and entry. Each failed at the source tactic.

- Adding `boundedMap_total (updated p a)` alongside the framed contract
  for that array gave `multiple applicable source contracts`. Both
  specifications accept the third input but differ on preservation.
- Supplying only the framed contracts for `b` and `a` gave
  `no source domain could be proved`. The public `fail_if_success`
  retains just this case. The subsequent proof on the same goal passes.
- Replacing the embedding with `Ramp.imports.Implementation.embedding`
  gave `no source contract for call` in the reached program. The existing
  example verifies equality of the numeric helper indices, which is
  insufficient to identify the program.

## Checks

All Lean checks used the pinned public imports, isolated WSL slot 1,
the shared exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. There
were no heartbeat failures, timeouts or unrelated elaboration errors.
Scratch `#print axioms` for `adjustTotal`, `adjustBudget`, `adjustBounds`
and `repeated` reported only `propext`, `Classical.choice` and
`Quot.sound` both before and after adding the refusal.
A fresh copy matched the Windows source byte for byte and compiled
without diagnostics. Comparing from `adjustBudget` onward with the
original scratch proof confirmed the budget and repeated tests were
unchanged. No other consumer or registration was edited.
