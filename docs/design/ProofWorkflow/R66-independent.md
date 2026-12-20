# R66. Scalar arguments of a borrowed write

## Independent application

`Examples.Language.BorrowedWrite` supplies an existing update wrapper.
Its mathematical input is an array, index and replacement. The actual
input is a borrowed buffer with two scalar fields at the current heap.
This tests the fact reuse, heap and word-safety parts of the
25/25/20/15/10/5 priorities. The initial investigation used scratch
proofs. The follow-up below also checks the published rules in the guide.

## What blocked arithmetic

For `putRepresentation.input.Rel (a, i, v) (Implementation.put_args xs j x) h`,
`with_observations [represented, represented.2]` exposed the index as
`Representation.nat.Rel` on a generated tail/head projection. The final
field still used `ArgumentRepresentation.single`. Selection alone did
not let `omega` transport the mathematical index bound to `j`.

The following ordinary simplification exposed the actual fields.

```lean
simp only [putRepresentation, FunctionRepresentation.ofArgument, Implementation.put_args,
  ArgumentRepresentation.cons_rel, ArgumentRepresentation.single_rel,
  Representation.array_rel, Representation.nat, Representation.ofEmbedding_rel,
  Function.Embedding.refl_apply] at represented
obtain ⟨_, index, payload⟩ := represented
```

Even after splitting the conjunction the displayed `i = j` and `v = x`
did not suffice for `omega`. Syntactic guards confirmed that both
equalities had carrier `Value .nat`. With the same hypotheses,
`change i = j at index` and `change v = x at payload` let `omega`
prove `j + 1 ≤ a.size ∧ j < 2 ^ w ∧ x < 2 ^ w`. This isolates a
presentation issue after unpacking the relation.

The same arithmetic proof also passed with one targeted simplification
in place of both `change` commands. This is the shorter choice when
both coordinate names must remain available.

```lean
guard_hyp index :ₛ @Eq (Value .nat) i j
guard_hyp payload :ₛ @Eq (Value .nat) v x
fail_if_success omega
simp only [Value] at index payload
guard_hyp index :ₛ @Eq Nat i j
guard_hyp payload :ₛ @Eq Nat v x
omega
```

The syntactic guards check the actual carrier before and after the
rewrite. This consumer gives no reason to add another tactic.

## Ordinary solution for the actual wrapper

Substitution avoided the whole simplification list. The scratch proof
kept the original `put_refines` statement and the existing `put_total`
specification. After introducing the mathematical triple and applying
`(put_total a).consequence`, both branches worked directly.

```lean
· intro args heap represented
  obtain ⟨seen, rfl, rfl⟩ := represented
  exact ⟨seen, hi⟩
· intro args heap value finish represented result
  obtain ⟨_, rfl, rfl⟩ := represented
  obtain ⟨_, update⟩ := result
  exact update.contents_setIfInBounds
```

The complete `put_execute_le` proof passed with that refinement and its
original launch, `put_measured`, `putCost.invocation`, returned heap,
cell frame and cursor equality. The additional measured-entry probe
used the same substitution and `current.size_eq` to transfer a mathematical
array length bound. No hidden coordinate adapter or public change was
needed. Prefer ordinary substitution when the fields are variables.

## Controls and validation

* Generic `Representation.ofEmbedding e` gives only `e i = x`. Treating
  it as `i = x` failed. `RepresentationFits.ofEmbedding` and
  `RepresentationFits.valueFits` transported a supplied fit of `e i`.
  Removing that premise blocked the proof.
* For every width, the successor embedding relates the fitting natural
  `2 ^ w - 1` to the nonfitting word value `2 ^ w`. The two values are
  provably different. Reducing a known carrier must retain the encoding.
* The existing `shapeExtends_changes_contents` gives an actual update
  from `#[7]` to `#[3]`. At identical arguments the old wrapper relation
  holds initially and is false on the extended final heap. No generic
  heap transport follows from shape or scalar equalities.
* Removing the input relation, descriptor room or replacement range
  independently prevented reuse. An early scratch control referred to
  a local eliminated by substitution. The final payload control instead
  applies the measured theorem and tests its actual remaining range goal.

All checks used private WSL `agents/r66-independent`, the pinned public
Lean path, `LEAN_NUM_THREADS=1`, the exclusive slot 2 lock and
`lean -j2`. No settings changed. The final wrapper file passed without
warnings. Scratch `#print axioms` reported only `[propext]` for the
generic encoding transfer and `[propext, Quot.sound]` for the successor
counterexample. It reported `[propext, Classical.choice, Quot.sound]`
for the arithmetic, measured entry, refinement, complete execution
and stale-heap checks.

## Published scalar rules

With the public R66–68 modules, the same borrowed-write arithmetic
passed in scratch from the original input relation and
`limits : i < a.size ∧ i < 2 ^ w ∧ v < 2 ^ w`.

```lean
expose_observations +scalars [represented, limits] simp [putRepresentation,
  FunctionRepresentation.ofArgument, Implementation.put_args,
  ArgumentRepresentation.cons_rel, ArgumentRepresentation.single_rel]
omega
```

The author still identifies the generated argument layout. No carrier
changes, projection lemmas for the embedding or private adapters remained.
For the original refinement I would still substitute the two variables.

The checked `SelectedEvidence.writeFields` uses only the existing guide
imports. It keeps both sets of coordinates for a borrowed array, native
index and encoded payload. Selecting the product relation and range
conjunction together requires only `Representation.array_rel` as a hint.
Arithmetic transfers the index and both word bounds. The payload premise
is on `encode v`. A bound on `v` alone failed to yield the encoded bound
or an identity equation for an arbitrary embedding. With successor and
`v + 1 = 2 ^ w` the guide proves both inequality of the words and failure
to fit. Generalizing the heap blocked reuse of the input contents.

The first guide probe warned about a premise used only by a negative
control. Marking that binder `_small` retained its selection. The full
Windows chapter copied to private WSL scratch passed without warnings,
including the original controls. The separate borrowed-write probe passed
as well. Under the same slot 2 lock and settings, `#print axioms` reported
only `propext`, `Classical.choice` and `Quot.sound` for `observe`,
`readAfterStore`, `writeFields` and the scratch `BorrowedWrite.fields`.
