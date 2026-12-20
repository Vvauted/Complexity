# R83 arbitrary preloaded histories

## Design before checks

Keep `SplayRunHistory` and both public space statements unchanged. The
constructed history in `Splay.Sequence.run_with_space` already has a
`CallSeries.History` with indexed calls and retained `Within` proofs.
Use `chain.heapAccesses_card_le kept` there. An externally supplied
history gives runner equations and memory, without those depth witnesses.
It cannot supply `kept` directly.

The Splay client must recover the represented tree at index `i`, use
inorder preservation for uniqueness and the common node count, restore
separation, and supply memory, query fit, buffer fits and capacity to
`splay_execute_within`. The recorded time upper bound alone does not
identify a duration or a stack interval.

Generic work begins at the two successful runner equations. Check whether
a single invocation rule can transport the physical bound from the typed
outcome to the recorded steps at exactly the same program, arguments,
limit and entry. Compare against directly eliminating the equality of
results. Test the independent offer history and the arena interface,
which carries depth in its type. No extra rule is justified for a mere
renaming of determinism.

For a common cover try the existing finite union membership/subset rules,
`Ram.subset_initialSegment_of_lt`, `Finset.card_le_card` and
`Ram.initialSegment_card_le`. They should avoid a fresh injection proof
and count overlapping addresses once. Check an empty range, wrong entry
or duration and a smaller unsupported cover. Host setup, input loading,
scheduling and exact live space remain outside this observation.

## Result and proposed scope

A private `FunctionExecution.Within.below_of_run` passed for both the
unchanged Splay statements and an independent preloaded update series.
The proposed rule takes `evidence : outcome.Within depth`, a recorded
`LocalCompiler.Function.runUntil` equation returning
`some ⟨target, steps, .halted⟩`, and membership in the raw
`Ram.heapAccesses` for those steps. The program, function, context size,
encoded arguments, heap limit and entry come from the same outcome.
It concludes the usual strict cap
`limit + (depth + 1) * ABI.frameSize (programControl program)`.
It uses `Option.some.inj (recorded.symm.trans outcome.run_halted)`,
projects steps and applies `evidence.heapAccesses_below` after transport.
It needs neither equality of typed outcomes nor equality of source heaps.
It works at the physical invocation boundary.

In Splay, after the unchanged per-index recovery of `within`, the rest is

```lean
exact within.below_of_run (history.run i lt) touched
```

The cardinality statement then uses existing results alone.

```lean
exact (Finset.card_le_card (Ram.subset_initialSegment_of_lt fun _ member =>
  accesses_below history input capacity keysFit leftFit rightFit queriesFit member)).trans
    (Ram.initialSegment_card_le _ _)
```

This removes the manual injection. The pointwise-to-cover rule lives in
`Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation`.
No additional width premise is needed for this direction. The width and
stack obligations in the invocation proof remain. A cardinality-only
helper would duplicate this composition.

For `Examples.Language.OfferPrefix` I checked an arbitrary
`lowerSeries` history without a retained depth proof. Capacity at zero
internal depth and word fit for the offers are explicit. The history
supplies current contents and memory, and its post supplies the index
bound. `ram_launch` and `lowerBudget.execute_within` recover the typed
invocation. The same transport uses `history.run i lt` and the raw union
member. The total cover is the heap plus one frame. When `kept` is
available, prefer the existing `lower_prefix_space` proof.

`FunctionArenaExecution` already carries depth. `ArenaSeries.Run`
retains actual access unions and uses the maximum frame allowance,
including seed variants. `Examples.Language.ArenaSeries.execute` for
linked-list pushes already applies this directly. No transport is needed
there. `Array.Footprint` supplies array-specific intervals, which do not
cover the stack by themselves. The public program-level `Execution.result_eq`
compares two program executions, whereas the arbitrary Splay input supplies
a raw preloaded runner equality.

## Validation and recommendation

The pinned WSL slot 1 scratch check passed under the exclusive lock
with `LEAN_NUM_THREADS=1` and `lean -j2`. The transport rejected membership
at an independent entry, membership for `steps + 1`, and the smaller
heap-only cap. These check what the rule can justify, without asserting
that every run touches a stack word. For the offer series the empty
history reduced to the empty finset. For any common finite cover,
`history.mem_heapAccesses_iff` exposed the indexed call and
`Finset.card_le_card` bounded the union by that cover. No custom
`biUnion` induction was needed.

Scratch `#print axioms` for the transport, its refusal checks, the Splay
cardinality proof, the offer space proof, the empty case and the common
cover case reported only `propext`, `Classical.choice` and `Quot.sound`.

Recommend only the single raw-run access rule in
`FunctionExecution.Space` if the coordinator wants the bridge. It removes
the runner and count manipulation for both clients. Keep the membership
split in the history proof and reuse existing cover lemmas. No public
Lean changes were made during investigation.

## Public implementation

`Complexity.Computability.Ram.Compiler.Language.FunctionExecution.Space`
now defines `Ram.LanguageCompiler.FunctionExecution.Within.below_of_run`.
The final rule generalizes the scratch prototype to any
`recorded : RunResult (Ram.State w)`. The supplied equation ends in
`some recorded`. Its equality with `outcome.run` identifies the entire
result by `Option.some.inj`, so rewriting membership at `recorded.steps`
allows direct application of `evidence.heapAccesses_below`. There is
no new halt, duration or end-state hypothesis.

The Splay migration retains both original statements and the full
per-index recovery of capacity and representation. Its explicit halted
record supplies the raw result. Both the arbitrary Splay history and
`CallSeries.History.heapAccesses_card_le` now use the same existing
initial-segment subset and cardinality lemmas. The latter still obtains
the address bound directly from retained evidence. The import of
`Arena.Space.Automation` depends only on `Ram.Execution.Space` and
does not lead back to either history.

## Final checks

All three copied Lean files passed separately with the original slot 1
settings. The first Splay attempt preceded publication and lacked the
new field. During publication a scratch copy of the rule then collided
with the newly available declaration. Removing that copy and importing
the pinned module resolved the issue. The exact Splay file also passed
alone with its own imports.

The published rule accepted both the explicit halted result in Splay
and `kept.below_of_run (history.call i hi).run mem` on the independent
offer history. The wrong entry, extra step and heap-only cap controls
were again rejected. Scratch `#print axioms` for the new rule, both
Splay proofs, the series cardinality proof, the raw-result check and
the refusal controls reported only `propext`, `Classical.choice` and
`Quot.sound`.

## Address-cover import cleanup before the final gate

Moved the general `Ram` declarations to
`Complexity.Computability.Ram.Execution.AddressCover`, importing
`Complexity.Computability.Ram.Execution.Space`. Compared the new file
against the original source block. The namespace, section variables,
documentation, statements and proofs match verbatim for
`addressInterval_subset`, `subset_initialSegment_of_lt`,
`Exec.heapAccesses_subset_add`, `Exec.heapAccesses_subset_of_invariant`
and `Exec.mem_eq_of_writes_subset`.

`Arena.Space.Automation` imports the new module, retaining the original
names for existing consumers. The remaining `Footprint` declarations
and tactic text are unchanged. Their surrounding variables retain
`w`, `code`, `start` and `n` in that order. Verified both history
modules import `Execution.AddressCover` directly instead of importing
the tactic module. No umbrella changes. The preceding Lean checks were
before this split. The coordinator owns the final post-split compilation.
