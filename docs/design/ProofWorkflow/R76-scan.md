# R76 Two discarded calls over disjoint views

## Consumer selection

I tested the exact statement of `boundedMapPair_total` from
`Examples/Language/TraversalComposition.lean`. The scratch proof imports
`Examples.Language.Traversal`, `Complexity.Language.Verification.Path`
and `Complexity.Language.Heap.Automation`. It does not import the
existing pair proof. There are no compiler, width or resource premises.
The coordinator owns any driver extension.

The native `boundedMapPair_spec` already closes with generated specs
and `source_vc`. A direct WP proof is useful when the goal itself is
the generated total contract. It can avoid passing through the native
triple, the existential evaluation theorem and the generated evaluation
equivalence. Keep the native proof for clients of the triple.

Other inspected consumers have different needs.

* `SegmentBeats/Machine/Source.lean` already has the children's exact
  evaluations and the push and join equations in `Visit.eval`. Its
  `source_eval` proof directly reuses those facts.
* `Scope.body_model_spec` uses a worker contract followed by an early
  return test. The goal is a model contract. The author still needs
  `invariant_step` and `invariant_done` after the actual worker effect.
* `Complexity.Language.Buffer.Map` uses `TotalWP.callOfEq` with a
  transported signature. It needs both a returned value conversion
  and preservation of input and output before a write. An ordinary
  fixed-table call test alone does not settle that transport problem.

## Actual WP and checked proof

The generated pair body has parameter types
`[.buffer .nat, .buffer .nat, .nat]` and result `.unit`. Its shape is
`(.call boundedMapId leftArgs .skip).seq ((.call boundedMapId rightArgs .skip).seq (.ret .unit))`.
Applying `TotalWP.call` directly at function entry failed to unify the
call with the enclosing sequence. The following worked with the
unchanged generated pair contract.

```lean
apply FunctionTotal.of_wp
intro args h
rintro ⟨left, right, sep⟩
source_path
apply TotalWP.call (boundedMap_total_frame leftContents)
· exact left
rintro _ middle ⟨mappedLeft, frameLeft⟩
source_path
apply TotalWP.call (boundedMap_total_frame rightContents)
· exact frameLeft.contents sep right
rintro _ finish ⟨mappedRight, frameRight⟩
source_path
refine ⟨frameRight.contents sep.symm mappedLeft, mappedRight, ?_⟩
intro kind other a l r old
exact frameRight.contents r (frameLeft.contents l old)
```

The input is `xs.Contents h leftContents ∧ ys.Contents h rightContents ∧ xs.Disjoint ys`.
For either array `a`, the actual type of `boundedMap_total_frame a`
uses `Implementation.boundedMap_contract` with the following predicates.

```lean
(fun xs _ heap => xs.Contents heap a)
(fun xs limit heap _ finish =>
  xs.Contents finish (a.map fun x => min (x + 1) limit) ∧
  xs.PreservesOutside heap finish)
```

Both calls target the same function. The first consumes the left
observation on `h`. Its frame transports the right observation to
`middle` using separation. The second consumes that observation at
`middle`, maps the right array and transports the first result to
`finish` using symmetric separation. For any cell kind and external
view the final universal clause composes both frames using its two
disjointness assumptions. Disjoint slices can share an object.
No heap equality was assumed. The two unit values are discarded by
the generated skips. Each skip drops its binding and retains its
call's heap.

## What the driver needs to do

The intended source-only invocation after opening the function and
unpacking its input is

```lean
source_path calls [boundedMap_total_frame leftContents,
                   boundedMap_total_frame rightContents]
```

This is proposed syntax. Consume the contracts in reached order,
including repeated targets. Neither an indexed read hint nor callee
unfolding is necessary here. The first input follows by direct evidence.
Introduce a fresh result and heap after each call, expose the conjunction
of mapped contents and preservation, and let the existing path steps
handle the skips, sequences and return. For the second input the original
right observation alone has the wrong heap.

I tried `buffer_frame` directly at the second input and on the outer
preservation conclusion. Search failed on the generated coordinates.
The input retained `Implementation.boundedMap_onArgs`, the first frame
retained the head of an evaluated argument list, and the reached heap
was a projection of the state after dropping the unit result. The
following explicit changes sufficed for the second input.

```lean
change Buffer.PreservesOutside args.head h middle at frameLeft
-- At the second call's input goal
change Buffer.Contents args.tail.head middle rightContents
buffer_frame
```

For the universal frame clause I also changed the second frame to
`Buffer.PreservesOutside args.tail.head middle finish` and the target
to `other.Contents finish a`. Then `buffer_frame` closed it. I retained
`frameRight.contents sep.symm mappedLeft` for the first mapped result.
These changes were private diagnostics. The direct term proof above
requires none of them. A useful driver should normalize the input and
postcondition projections for frame search or apply the typed frame
consequence directly. Leave the exact precondition open on failure.
Keep the outside-view quantifiers and the final mathematical conjunction
available to the author.

## Rejections and validation

* After entering the first sequence, a plain retry could not cross the
  call. Applying the right-array specialization there and offering the
  right observation failed at the actual left input.
* At the second input, `exact right` failed. Removing separation, the
  first frame or the initial right observation independently prevented
  frame closure after normalization.
* At the final heap, `exact mappedLeft` failed. Removing the second
  frame prevented preservation of the external observation.

The direct proof and the normalized control version each passed in
private WSL `Pair.lean` under the slot 2 exclusive lock with the pinned
public modules, `LEAN_NUM_THREADS=1` and `lean -j2`. Each successful
`#print axioms pair` reported only `propext`, `Classical.choice` and
`Quot.sound`. No public Lean edits, settings or shared builds changed.

## First r76-call check

The proposed ordered command crossed both discarded calls and closed
both preconditions. In `refine ⟨?_, by assumption, ?_⟩`, the right output
was available immediately. Plain `buffer_frame` failed on the final left
output and the external preservation goal. The projected observations
used `args.get .here` and `args.get (.there .here)`, while the supplied
separation facts used `args.head` and `args.tail.head`. Aesop forwarded
the symmetric disjointness facts but did not connect the projected
frames. This was a final postcondition issue, not a missing call input.

On r76-call, replacing the two final `buffer_frame` steps with
`heap_frame` closed the full proof without coordinate changes. An
extra contract was rejected after the completed path. An incomplete
list left the next call unfinished. One diagnostic shell wrapper
returned nonzero despite printing the expected goals and axiom list.
The direct Lean check then exited 0. I removed a redundant positive
goal-count check flagged by the linter.

## r76-coordinates and the checked guide

On r76-coordinates both final goals closed with plain `buffer_frame`.
This worked first with unpacked inputs and then with just
`intro args h ready`. The latter is the proof in
`docs/ComplexityDocs/Verification/PathFrames.lean`. Only the negative
control removing separation opens `ready` by hand. No manual projection
of a callee postcondition, transport lemma, embedding, read hint or
generated local is needed. The author supplies the two framed contracts
in order, splits the final conjunction, uses the second result directly
and introduces the external view and its premises.

With local goal printing in scratch I checked what the guide's
`fail_if_success` guards detect. Each guard tests whether the step
left only the final postcondition.

* Without separation the second input remains before that postcondition.
* With `boundedMap_total leftContents` in place of the first framed
  contract, the same input remains. The mapped output alone supplies
  no observation of the other view.
* Reversing the contracts leaves both inputs, first the right array
  requested on the left view and then the left array on the right view.

There was no projection mismatch on either successful frame goal.
One diagnostic detail remains. When input search fails, the displayed
goal still starts with `Implementation.boundedMap_onArgs` applied to
`Args.eval` and the heap projection of the tail of the bound result
state. For the second call this reduces to
`args.tail.head.Contents middle rightContents` on the first returned
heap. The initial observation is not silently accepted there.

The unpacked diagnostic run and final packed guide each exited 0
on r76-coordinates under the same private WSL slot 2 lock and settings.
`#print axioms ComplexityDocs.Verification.PathFrames.pair` reported
only `propext`, `Classical.choice` and `Quot.sound`. The checked file
matched the Windows guide after removing the axiom command and
normalizing line endings. The original native production proof and
guide registration were left unchanged.
