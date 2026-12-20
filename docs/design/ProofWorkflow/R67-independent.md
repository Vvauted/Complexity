# R67 Induction over field copies in pairs

## Design

This independent probe covers the control-flow part of the standing
25/25/20/15/10/5 priorities. I used the existing compiler function
`Ram.LanguageCompiler.copyFields` on `List Expr` and the statements of
`copyFields_noSharedWrites` and `copyFields_stmtSize`. The coordinator
owns any selector changes. All comparisons here use ordinary Lean and
the existing `branch_induction` in private scratch.

The function advances by one field. The proof experiment groups two
successive assignments, leaving the emitted program unchanged. This
matters at the end of the list because the singleton emits an assignment
without a trailing skip. A two-field block ending the list has a different
statement shape from a block followed by another field.

## Existing alternatives

* The library proofs already use ordinary list induction generalizing
  the destination. For the effect statement I also checked
  `induction dst, fields using copyFields.induct`. The recursive case
  gives the fact at `dst + 1` and `next :: rest` directly. Its proof is
  `exact ⟨trivial, ih⟩`. This is sufficient for the actual recursion.
* `#check List.twoStepInduction` reported an unknown constant in the
  imported environment. Ordinary equation matching nevertheless proved
  the following principle by structural recursion.

```lean
private theorem direct (P : List Expr → Prop) (empty : P []) (one : ∀ x, P [x])
    (pair : ∀ x y ys, P ys → P (x :: y :: ys)) : ∀ xs, P xs
  | [] => empty
  | [x] => one x
  | x :: y :: ys => pair x y ys (direct P empty one pair ys)
```

This writes the handlers explicitly and avoids all layout knowledge.
For generated handlers I checked the existing alternative below.

```lean
private def pairs := branch_induction (fields : List Expr) =>
  induction fields using List.brecOn
  rename_i xs below
  cases xs with
  | nil =>
    clear below
    branch_case empty
  | cons x xs =>
    cases xs with
    | nil =>
      clear below
      branch_case one
    | cons y ys =>
      have ih := below.2.1
      clear below
      branch_case pair
```

`#print List.below` showed a list recursor with `PUnit` at nil and
`motive tail ×' tail_ih` at cons. On `x :: y :: ys`, `below.1` gives
the immediate tail, `below.2.1` gives the suffix `ys`, and `below.2.2`
is the remaining evidence for `ys`. Replacing the two lines before
`branch_case pair` with `rcases below with ⟨_, ih, _⟩` also compiled.
Both express the position. The generated pair handler receives only
the required fact `P ys` after its three data arguments.

## Consumers and residual work

Both fresh proofs used `induction fields using pairs generalizing dst`.
The first attempt omitted `intro dst` in the pair handler. The goal still
quantified over registers, so constructing the conjunction and rewriting
the copy each failed. Introducing the register before splitting `ys`
fixed both. No private transport lemma or change to the statements was
needed.

* For shared writes the empty suffix needs `⟨trivial, trivial⟩`. A
  nonempty suffix needs `⟨trivial, trivial, ih (dst + 1 + 1)⟩`.
* For exact code size the nonempty suffix uses two copy equations and
  two `LocalCompiler.stmtSize_seq` equations before rewriting by the
  hypothesis. Assignment size, mapped expression lengths, list sum and
  length simplify the arithmetic for `omega`. The empty suffix uses the
  singleton equation directly. The result retains the actual sum of
  compiled expression lengths plus the number of fields.

These are a compiler effect and a resource equality. The probe does
not establish source termination or an execution-time bound.

## Controls and recommendation

With arbitrary motives `P Q`, separate lists `ys other` and evidence
only for `List.below (motive := P) (x :: y :: ys)`, the following
checks passed under `fail_if_success`.

* The second projection cannot prove the parent, `P other` or `Q ys`.
  Separate assumptions of the last two types were deliberately present.
  Neither assumption itself proves `P ys`.
* The immediate projection cannot prove `P ys`. Projecting
  `below.2.2.1` for `P ys.tail` fails while `ys` is unknown. No extra
  split was used to obtain a child.

There is a distinct open-input issue. Lean accepts
`have inferred : P _ := below.2.1` and infers `ys`. A selector requiring
a determined request must check for unresolved inputs before unifying
with a projection. The controls tested ordinary projections, not a new
selector or its search policy.

For this list the one-step eliminator suffices, and ordinary matching
or one destructuring pattern handles stride two. A typed selector would
remove the positional pattern when generating shared handlers. It would
still leave the singleton split, destination generalization and actual
size equations to the author. This example alone does not justify a
new command.

## Validation

Private WSL `Fields.lean` imported the pinned public `BranchInduction`,
`CodeSize` and `Effects` modules. The final `lean -j2` check under the
exclusive slot 2 lock with `LEAN_NUM_THREADS=1` exited 0. Each
`#print axioms` for `pairs`, `destruct`, `controls`, `immediate`,
`direct` and `safe` reported no axioms. The exact size proof `size`
reported only `propext` and `Quot.sound`. No public Lean edits or
shared builds were made.
