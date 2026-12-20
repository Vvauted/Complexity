# R83 · Reused scratch and recorded calls

## Design

Separate the proof that an address belongs to a particular invocation from
the proof that a finite set fits in a cover. Check the latter on scoped
allocation and the former on repeated conditional updates. Keep host request
preparation outside the measured calls.

## What already composes

* In `ScopeCompiled`, `make_runUntil` returns the contents, cursor equation,
  address cap and cardinality for one halted invocation. The loop calls
  `work` with nested scratch. The cursor advances by one retained result
  word. The actual workspace allows the incoming prefix, that word, two
  arrays of length `n` and two compiler-sized frames. The caller still
  proves readiness and launch constraints. `make_spaceBound` already uses
  `outcome.spaceBound_regions` for the seeded execution.
* In `ArenaSeries`, each `LinkedList.Batch.push` proves the returned root,
  representation, object count and three-word cursor advance against the
  actual call. `Run.append` links a second schedule at the exact returned
  session and finished model, sums steps, unions accesses and takes the
  maximum frame count. Use `(first.append second).heapAccesses_card_le`
  or `seeded_card_le_max` with a seed extent. `seeded_nil` retains only the
  seed. A common limit and program fix the stack base and frame size.
  The client supplies payload fit, room at each request and the frame
  allowance. No separate union induction is needed.
* For a single RAM execution split into phases, `ram_footprint` accepts
  real `Exec` prefixes and subset proofs. It splits the footprint union
  before counting, widens intervals and charges a union used as the cover
  additively. Reuse one cover when intervals overlap. Independently
  launched calls need their own starts, even when placements agree.

## Two kinds of Splay history

`Splay/Sequence.lean` constructs a chain with `exists_history_with` and
retains `Within (initialTree.numNodes / 2)` for each call. The projected
history's union is covered by `chain.heapAccesses_card_le kept`.
`Splay/Complete/Space.lean` accepts an existing history with runner
equations. It reconstructs each input from the representation, inorder
preservation, uniqueness and separation, uses inorder length for the common
node count and applies the capacity and width facts at the recorded entry.
The new outcome's steps still have to be identified with the recorded
steps before using its address bound. A returned cursor or equality of
logical outputs alone gives no such identification.

## Private checks on public clients

The scope probe keeps the original `make_runUntil` launch, output contents
and cursor equation. For the distinct words in the seeded union, take
`below` directly from that theorem. The following closes the goal.

```lean
have le : cursor ≤ workspaceWords cursor n := by unfold workspaceWords heapLimit; omega
ram_footprint [Ram.subset_initialSegment_of_lt below] within
  Ram.initialSegment w (workspaceWords cursor n)
```

The same hint fails to put all touches inside the entry prefix alone.
This checks that containment is required. It makes no assertion that every
run touches every reserved word. For an arbitrary address set with a
pointwise cap, even the injection proof in `Complete/Space` can be replaced
by the following composition from `Arena.Space.Automation` and
`Execution.Space`.

```lean
exact (Finset.card_le_card (Ram.subset_initialSegment_of_lt below)).trans
  (Ram.initialSegment_card_le _ _)
```

The independent update probe uses `Offer.lowerSeries`. Each request reads
the old value, conditionally writes the minimum and records a cell update
and step bound. When constructing a run, `lower_history_within` already
gives exactly what `history.heapAccesses_card_le kept` expects. The harder
case starts with a supplied history `h`, depth-zero capacity and fitting
offers. `h.mem_heapAccesses_iff` selects the actual call. The current
contents come from `h.valid`, the legal index from `(h.post i hi).index_lt`
and the representation from `h.memory`. Thus `ram_launch` and
`lowerBudget.execute_within` apply at the recorded heap and entry without
assuming a new intermediate state or an additional index premise.

Direct `exact kept.heapAccesses_below touched` fails for the newly
obtained `out`. The recorded call has its own result. Initially, using
both `.run_halted` equalities under `congrArg Ram.RunResult.steps` failed
at `Option.some.inj`. Lean expected the original result records and got
records rebuilt with an explicit halted reason. Both typed calls expose
the raw runner equation, so this works without any private adapter.

```lean
have same : (h.call i hi).result.steps = out.result.steps :=
  congrArg Ram.RunResult.steps (Option.some.inj ((h.call i hi).run.symm.trans out.run))
rw [FunctionExecution.heapAccesses, same] at touched
exact kept.heapAccesses_below touched
```

This gives the common cap `limit + (0 + 1) * Ram.ABI.frameSize
(programControl Ops.program)` for the whole history. The cardinality
composition above closes it. The zero prefix reduces to the empty set by
`simp [CallSeries.History.heapAccesses]`. Two further `fail_if_success`
checks prevent treating a start at `h.entries (i+1)` or a duration of
`out.result.steps + 1` as the identical access set by reflexive inclusion.
These check definitional alignment only. Different executions can still
touch equal sets.

The final isolated WSL slot 2 check used the pinned modules under the
exclusive lock with `LEAN_NUM_THREADS=1` and `lean -j2 Space.lean`.
It passed all guards. `#print axioms` for `Scope.seeded`, `Offer.empty`
and `Offer.recorded` reported only `propext`, `Classical.choice` and
`Quot.sound`. Splay and linked-list composition were inspected in source.

## Recommendation

The shared step worth extracting is a lemma on `out.Within depth` accepting
a `runUntil` equation for the same code, argument words, limit and entry
with a recorded result, plus membership in raw accesses at that result's
step count and that exact start. Return the usual pointwise cap. Compare
the equation with `out.run` internally and transport just the count.
This accepts the explicit halted record in Splay and the raw record in
Offer. Check a wrong entry and a changed count against the lemma itself
if implemented. Keep the caller responsible for reconstructing the
launch and justifying a common depth. Existing subset and interval tools
suffice for counting. No change to history storage or live-space claims
is needed.

## Published rule consumer

[RecordedSpace](../../ComplexityDocs/Verification/RecordedSpace.lean)
imports `Examples.Language.OfferSeries` and obtains the new rule through
`CallSeries.Space`. In `lower_space`, the final step after the existing
budget application is now

```lean
exact within.below_of_run (history.call i hi).run touched
```

The raw recorded result is inferred. The rule identifies the whole result
internally, eliminating the local step equality and access rewrite. There
is no private adapter. The supplied history remains arbitrary. The caller
still gives capacity and offer fit, projects current contents and index
safety, constructs the launch at the recorded entry and uses the original
total contract and budget. The guide also points to the direct retained
depth solution for callers constructing their own history.

The first slot 2 draft passed the new rule and all controls. With one
fixed runner equation, `fail_if_success` rejects membership using the
successor entry alone or one extra step alone. The same application
accepts the original membership. The smaller heap-only cover fails with
the actual workspace hint. The empty prefix has no touched words.
The two memberships used only inside failing tactics produced unused
variable warnings. Their names now have leading underscores.

The final Windows guide was copied into private WSL scratch and checked
with the pinned r83-rule modules under the slot 2 exclusive lock using
`LEAN_NUM_THREADS=1` and `lean -j2 RecordedSpace.lean`. It passed without
warnings. Scratch-only `#print axioms` for `lower_space`, `empty_prefix`
and `FunctionExecution.Within.below_of_run` each reported only
`propext`, `Classical.choice` and `Quot.sound`.
