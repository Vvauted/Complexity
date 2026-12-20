# R53. One history for compiled splay requests

## Design and ownership

The sequence and complete results needed the same typed calls, represented
trees, preserved cells and amortized prices. Only the complete path kept
the address evidence. The two paths assembled their plans and projected
their histories separately. The richer path also reduced the launch depth
and enlarged the resulting evidence again.

This application addresses the fact reuse and call composition priorities
in the 25/25/20/15/10/5 reference mix. The sequence author owns the
construction and arbitrary-history application. The independent series
exercise and generic API review belong to the other R53 owners.

## Construction and author obligations

* `Sequence` now defines `Complete.accesses` and `Complete.run_with_space`
  upstream of both sequence projections. The original imports still expose
  these declarations. The history fields and the six existing theorem
  statements retain their original text.
* The shared `splay_execute_within` takes a represented input, the preserved
  node count, capacity, buffer and query ranges, and actual entry memory.
  It proves the depth comparison once and passes it as `capacity` to
  `execute_le_within_of_rangePreserving`. The launch keeps the common
  allowance. The two projections of `splay_workDepth_at`, source totality,
  range preservation and `splayInvocationBound_le` justify the result,
  charge and `Within` evidence for one outcome. Both clients use this
  public lemma. There is no private adapter.
* `run_with_space` uses one `AdvancesWith` proof and one
  `exists_history_with` construction. The author still supplies the
  tree-specific invariant, successor representation, inorder and size
  preservation, the root equation and the link-cell frame. The single
  projection takes actual heaps, entries, halted targets, durations and
  resumption equations from the chain. The source and returned-word
  equations use the same root equality. `chain.heapAccesses_card_le kept`
  covers the union for exactly these entries and durations.
* The two sequence results project the telescoping or uniform estimate.
  `Complete.run` keeps both. The telescoping estimate retains the initial
  potential and final tree's potential. No projection constructs another
  history or repeats the amortized argument.
* An arbitrary `SplayRunHistory` lacks `Within` evidence. For
  `Complete.accesses_below`, the author still identifies the touched call,
  recovers its size from inorder and its input from the representation,
  then matches the recorded duration via the actual runner equation.
  `Complete.accesses_card_le` remains available for such histories.
  No extra field or stronger hypothesis is required.

The generic interfaces sufficed here. The remaining projection describes
application-specific observations. No library addition was needed.
Preloaded invocations include return and halt. Host loading and scheduling
remain outside the bound. Distinct accessed words do not measure peak live
storage.

## Validation

Used the isolated WSL `agents/r53-series` overlay with public Splay
objects and the pinned public Lean path. Each invocation used
`LEAN_NUM_THREADS=1` and the exclusive slot 2 lock with `lean -j2`.
All object output stayed in the overlay. The downstream checks queued
behind the shared build and resumed without intervention.

* `Sequence`, `Complete.Space` and `Complete.Execution` compiled in order.
* The unchanged `Complete.Storage`, `Complete.Semantics`,
  `Complete.AccessCost`, `Complete.Result` and `Complete.Checks` compiled
  against the overlay, including the empty batch and repeated requests.
* A scratch import of `Examples.Language.Splay.Complete.Result` reported
  only `[propext, Classical.choice, Quot.sound]` from `#print axioms` on
  `splay_execute_within`, `splay_sequence_runUntil`,
  `splay_sequence_runUntil_log`, `Complete.run_with_space`, `Complete.run`,
  `Complete.accesses_below`, `Complete.accesses_card_le` and
  `Complete.splay_tree`.

No Lean failures occurred. The scoped whitespace check passed with Git's
Windows line-ending warnings. Shared publication and full builds remain
with the coordinator.
