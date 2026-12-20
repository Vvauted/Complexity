# R60. Projecting an allocating append round

## Choice of consumer

`Examples/Language/ArrayIterationReady.lean` proves
`RepeatAppendReady.body_measured` for the native `repeatAppend` loop.
Each round calls the compiled append operation with the current record's
array and the captured chunk, then updates the record and decrements the
remaining count. The next allocation size depends on the current array.
The measured postcondition retains normal control and the exact cursor
increment. This is a non-tree consumer with two distinct bundles of facts.

- `valid : invariant w heapLimit model cursor` contains word ranges,
  both element bounds and a cumulative reservation inequality.
- `related : modelRel model locals heap` observes the heap-backed record,
  chunk and scalar locals. The generated product relation also contains
  the initial record. It cannot substitute for the current record.

The probe uses the original statement, imported append contract and
execution proof. All Lean work is private scratch. No algorithm or helper
representation was added.

## Existing proof options

Copying `valid` and `related` and destructuring the copies worked. The
same decomposition worked after `simp only [invariant]` on the first
copy and the following supplied characterization rules on the second.

```lean
  have fields := related
  simp only [modelRel, Representation.prod_rel, Representation.comap_rel,
    Representation.array_rel, Representation.ofEmbedding_rel] at fields
  rcases fields with ⟨remainingEq, ⟨leftObserved, copiesEq⟩, _, chunkObserved, _⟩
  change (model_state model).copies = locals.2.1.2 at copiesEq
  change model_remaining model = locals.1 at remainingEq
```

This exposes both observations at the actual heap. Both originals still
closed their original types by assumption. The two `change` steps matter
for arithmetic. Without them, `omega` failed on `locals.2.1.2 + 1 < 2 ^ w`
and `locals.1 < 2 ^ w`. Applying the loop's `ram_source_locals` to all
facts at that point still left both comparisons. The direct copy and
`rcases` version needs no characterization hints here, since these
particular relations reduce definitionally. It requires knowing the
generated tuple order and the location of both array fields.

## Selected observations

With the older interface, `with_observations [valid, related] => assumption`
failed on both the current array observation and the chunk element bound.
The following explicit selection worked in a complete proof.

```lean
  with_observations [model_rel_state related, model_rel_chunk related,
      model_rel_remaining related, valid.2.2.2, valid.2.2.2.2, valid.2.2.2.2.2] =>
    have chunkSize : (model_chunk model).size < 2 ^ w := by assumption
```

The proof still extracted `valid.1`, `valid.2.1`, `valid.2.2.1` and
`valid.2.2.2.2.2.2` for arithmetic and reserve rewriting. It named both
contents and both scalar equalities at their desired types by assumption.
The two element bounds were passed to `BufferCopy.append_arenaMeasured`
by assumption. Reusing `invariant_state_fits valid` and
`model_rel_state related` after the selection checked preservation of
both originals in a real application. The remaining proof retained the
positive round count, size multiplication, reserve recurrence, range
checks, actual imported call, returned cursor equality and final steps.

## Controls and interpretation

The scratch file guarded the two shallow-selection failures above and
also checked that neither array observation could be used at an arbitrary
other heap. Removing the chunk element bound while retaining the chunk's
representation failed to recover its payload range. Removing the locals
relation left the numerical invariant unable to supply the current
array. These are failures of selected projection and assumption, not
general unprovability claims. No assumption about separation was added.

Recursive conjunction projection would avoid naming the tails of
`valid`. Supplied representation equivalences can open `modelRel` on
a copy without a new per-consumer characterization theorem. Expose
the intermediate relation as well as the leaf facts so a representation
lemma can still consume it. The scalar equality issue remains a separate
normalization requirement. In particular, a successful projection test
alone does not imply that `omega` can use the result. A suitable acceptance
test is the actual measured append call and both scalar checks, keeping
the prefix and chunk at the original observation heap. The existing
direct destructuring proof already works when the author knows the
representation layout.

## Validation

Under `~/complexity-loop-night/agents/r60-independent` the proof variants
imported the pinned public `Examples.Language.ArrayIterationReady` and
`Complexity.Language.Tactic.Observations`. The final
`flock "$HOME/.complexity-loop-second.lock" lean -j2 Append.lean` used
`LEAN_NUM_THREADS=1`, passed without warnings and checked all three
versions of the original measured statement. `#print axioms` on
`measured_append`, `measured_direct` and `measured_selected` listed only
`propext`, `Classical.choice` and `Quot.sound`. No public Lean edits,
new settings or shared builds were needed.

## Second phase with ObservationRules

Changed the existing `body_measured` proof in
`Examples/Language/ArrayIterationReady.lean` using the published multi-hint
interface and a direct `Complexity.Language.Tactic.ObservationRules` import.

```lean
  expose_observations [valid, related] simp [invariant, modelRel, Representation.prod_rel,
    Representation.comap_rel]
  have copiesEq : (model_state model).copies = _ := (model_rel_state related).2
  have remainingEq : model_remaining model = _ := model_rel_remaining related
```

The copy and destructuring patterns, named range projections and explicit
local tuple paths are gone. The original proofs still supply the record
and chunk descriptor checks. The two buffer arguments to
`BufferCopy.append_arenaMeasured` are inferred from the contents proofs at
the actual `heap`. Assumption supplies both contents and both element bounds.
The result must still match the imported call's actual arguments. The
existing `reserve_model_step` supplies the reservation equation directly.
The positive round count and size inequality remain mathematical work.
The same measured call introduces its returned heap, target, cursor,
steps and postcondition. The final structural step and `omega` now handle
the scalar checks without naming their local positions. There is no new
private helper or change to the measurement, invariant or budget.

### Remaining normalization issue

Adding `Representation.array_rel`, `Representation.ofEmbedding_rel`,
the payload embedding and the identity embedding rules exposed the
representation coordinates. The scalar comparisons still failed.
Unfolding `model_state` and `model_remaining` only in the selected facts
also separated their arithmetic spelling from the existing size and
reservation expressions. Moving arithmetic to the end alone did not fix
this. With an unknown right operand, `by assumption` did not infer the
equality. The two typed equations above give Lean the mathematical left
side and infer the right side from the generated field proofs. They are
the remaining manual scalar bridge. A separate successful variant used
explicitly selected field proofs, but still required scalar alignment.

### Controls

The locked scratch proof with the new tactic checked original `valid`
and `related` by assumption after projection. It rejected an arbitrary
different heap for each buffer and an arbitrary different model for the
current array. Removing `related` prevented recovery of current contents.
Dropping the chunk element bound prevented recovery of its payload range
even with the represented chunk. Each negative was guarded by
`fail_if_success` before completing the intact measured round.
`#print axioms measured_append` reported only `propext`, `Classical.choice`
and `Quot.sound`.

A fresh copy of the entire edited file with only the axiom diagnostics
appended passed `flock "$HOME/.complexity-loop-second.lock" lean -j2
Examples/Language/ArrayIterationReady.lean` in the same pinned environment.
Both `body_measured` and its consumer `loop_ready` reported the same three
standard axioms. No settings or shared build outputs were changed.
