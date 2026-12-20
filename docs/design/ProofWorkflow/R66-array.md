# R66 append model observations

## Diagnosis

The implicit equality carrier after `Representation.ofEmbedding_rel` is
`Value Ty.nat` for every scalar here. Simplifying `Value` in the selection
along with identity embedding reduction did not solve the three final
width goals. The spelling of the mathematical projections also matters.
The original selection printed these relation leaves.

```text
observation✝⁶ : (Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel model.1 locals.1 heap
observation✝⁵ : (Representation.array CellTy.nat).Rel (Payload.programEmbedding model.2.1).1 locals.2.1.1 heap
observation✝⁴ :
  (Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel (Payload.programEmbedding model.2.1).2 locals.2.1.2 heap
observation✝³ : (Representation.array CellTy.nat).Rel (Payload.programEmbedding model.2.2.1).1 locals.2.2.2.2.1.1 heap
observation✝² :
  (Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel (Payload.programEmbedding model.2.2.1).2
    locals.2.2.2.2.1.2 heap
observation✝¹ : (Representation.array CellTy.nat).Rel model.2.2.2.1 locals.2.2.2.1 heap
observation✝ : (Representation.ofEmbedding (Function.Embedding.refl ℕ)).Rel model.2.2.2.2 locals.2.2.1 heap
```

A second selection with `Representation.ofEmbedding_rel` added these
equalities. Inspecting each equality's first argument confirmed the
carrier independently of the pretty printer.

```text
observation✝³ : (Function.Embedding.refl ℕ) model.1 = locals.1
observation✝² : (Function.Embedding.refl ℕ) (Payload.programEmbedding model.2.1).2 = locals.2.1.2
observation✝¹ : (Function.Embedding.refl ℕ) (Payload.programEmbedding model.2.2.1).2 = locals.2.2.2.2.1.2
observation✝ : (Function.Embedding.refl ℕ) model.2.2.2.2 = locals.2.2.1
```

## Checked body probe

Removing both local restatements works with ordinary simplifier terms
inside the existing selection. No new representation theorem is needed.

```lean
  expose_observations [valid, related] simp [invariant, modelRel, Representation.prod_rel,
    Representation.comap_rel, Representation.ofEmbedding_rel, Payload.programEmbedding,
    (Function.Embedding.toFun_eq_coe _).symm, Payload.programView,
    (model_remaining.eq_def model).symm, (model_state.eq_def model).symm]
```

The reversed equations recover the mathematical projections used by
the invariant. The reverse coercion rule exposes the actual payload
view. It does not assume that an arbitrary embedding is the identity.
The existing `ram_source_locals` normalizes the identity embedding.
This probe closed the entire body including the real append invocation
and arithmetic without modifying the original observations or goal.

The complete scratch `ArrayIterationReady.lean` also passed, including
the downstream loop, function resource and execution proofs. Under
the first exclusive WSL lock with the pinned public path and
`LEAN_NUM_THREADS=1`, `lean -j2 Examples/Language/ArrayIterationReady.lean`
exited 0 with no diagnostics. Scratch `#print axioms` for `body_measured`
reported `[propext, Classical.choice, Quot.sound]`.

An alternative was to simplify with `model_remaining`, `model_state`,
`Payload.programEmbedding`, `← Function.Embedding.toFun_eq_coe` and
`Payload.programView` throughout the context immediately before the
final arithmetic. This worked but touched unrelated observations.
Expanding the model projections early instead left subsequent
`roundSizeFits` and `roundSpace` arithmetic with inconsistent spellings.
The selection syntax takes terms, so a reversed simp modifier there
raised an elaboration error. The symmetric equation terms above avoid
that problem. In ordinary simp, reversing a definition by name also
failed. Its generated `eq_def` supplied the required equation.

## Isolating the scalar type and the projection

After `Representation.ofEmbedding_rel`, name just the current count
and copy equations `rem` and `cp` in scratch. With
`simp only [Value] at rem cp`, the printed carriers became `ℕ` for
those two and remained `Value Ty.nat` for the two initial-input
equations. All three final arithmetic goals still failed. Explicit
`change @Eq Nat _ _ at rem cp` with model projection unfolding but
without reducing the embedding's actual view still left the two
copy goals. These results distinguish the equality carrier from the
projection used for the mathematical operand.

## Public scalar selection

The migrated guard and body each use exactly the same selection.

```lean
  expose_observations +scalars [valid, related] simp [invariant, modelRel]
```

This removes the guard's repeated equality and local width proof,
and both repeated body equalities. The mathematical names come from
the selected inequalities. The existing heap relation supplies the
links to current locals. The original array observations, active-count
proof, allocation argument, actual append result, cursor and work
reasoning remain in use. No local representation lemma was added.

Scratch `fail_if_success solve` controls removed individual projected
facts before arithmetic and kept the other input fields in scope.

* For the guard, removing the current count equality prevented proving
  `locals.1 < 2 ^ w`. Removing both the count bound and the combined
  copies-plus-count bound also prevented it. Either numerical bound
  can constrain the count when the equality is present.
* The first body goal was
  `locals.2.1.2 < 2 ^ w ∧ 1 < 2 ^ w ∧ locals.2.1.2 + 1 < 2 ^ w`.
  Removing the copy equality, the combined bound or the active count
  separately blocked it. Clearing only the count equality still allowed
  the proof. Positivity refers directly to the mathematical count.
* The next goal was `target.length < 2 ^ w ∧ locals.2.1.2 + 1 < 2 ^ w`.
  The actual returned descriptor supplies the first conjunct. This
  goal also needed the current copy equality and closed without the
  count equality.
* The last goal was `locals.1 < 2 ^ w ∧ 1 < 2 ^ w`. It needed the
  count equality and closed without the copy equality. The similarly
  shaped initial-input equations did not substitute for current fields.

Both the complete migration and the separate control run exited 0
without diagnostics under the same locked WSL setup. The Windows
source matched the checked migration. Scratch-only `#print axioms`
for `guard_measured`, `body_measured`, `loop_ready`, `function_measured`,
`body_ready`, `function_resources` and `execute` each returned
`[propext, Classical.choice, Quot.sound]`. The public statements,
resource limits, prices and input domain are unchanged.
