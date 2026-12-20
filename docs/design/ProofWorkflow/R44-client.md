# R44 client. Publishing a patched record

## Design and baseline

The 25/25/20/15/10/5 priorities put this trial in physical framing and
reuse of supplied effects. The coordinator owns search and shared builds.
This client takes a worker's absolute frame and the array it reports at
the reached heap. A successful write through an overlapping header view
stamps the record there. Both views name the same object and the header
starts at the selected record cell. The worker may also edit that cell.
A second trial joins two arbitrary patch sets and a final singleton.

The initial WSL probes target the public 7146672 environment. Scratch
files and matching logs are under `~/complexity-loop-night/agents/r44-client`.
`Baseline.lean` verified the first result but Lean parsed the second name
`seal` as a keyword. `Manual.lean` uses `stampPair` instead. The comparison
puts `fail_if_success heap_frame` immediately before each direct proof.

* `stamp` already gets the updated array by `heap_frame`. The frame costs
  one term, `(patch.mono region).trans (.write written slot)`.
* `stampPair` costs one term,
  `(a.trans_union b).trans_union (.write_singleton written)`.
  The existing `trans_union` avoids spelling out inclusion proofs.
* Neither comparison uses a local lemma or private adapter.

## Old path checks

WSL inherited the Windows checkout at `/mnt/c/Users/vvauted/Documents/bench/Complexity`
after the single relative change into the project. All checks run in the
isolated client directory with the shared public Lake path, one job at
a time under `flock "$HOME/.complexity-loop-second.lock"`, using
`LEAN_NUM_THREADS=1` and `lean -j2`. No shared build.

`Manual.lean` passed. Both old searches failed as expected. Both
`#print axioms` results list only `propext`, `Classical.choice` and
`Quot.sound`. `Controls.lean` also passed. It constructs a fresh two-cell
record in an arbitrary heap, writes 9 at index 1 and 7 at index 0, and
applies `stamp` with a singleton worker permission inside a two-cell
allowance. The result is `#[7, 9]` and the combined frame. The worker and
caller use the same view here. This witnesses satisfiable premises with
genuinely different permissions. Removing the inclusion, slot membership,
worker frame or write individually blocked the old search. Only the paired
positive and negative results on the revised tactic can show selectivity.

`Narrow.lean` passed with an unused-variable warning on the deliberately
disconnected frame. Its concrete witness also proves that allowing only
the stamp cell is false. Read 1 changes from 0 to 9, whereas the proposed
smaller frame would force those reads to agree. The scratch controls also
try the reverse inclusion with the forward inclusion removed.

## Adaptation

The public proof keeps the statements from `Manual.lean`. It uses only
`Heap.Automation` and removes the explicit dependency on `Heap.CellUpdate`
for `trans_union`. Each frame expression becomes one tactic invocation.
The mixed proof checks failure with the worker inclusion removed before
using it. No private adapter, local support proof or custom search rule
was added. The tests with constructed heaps stay in scratch.

An early `Trial.lean` made by filtering the manual proof lost the bullet
on the second conjunct. It failed with a misplaced tactic and an open
conjunct. The independent join and mixed controls also failed before
the shared public module was rebuilt. Discard those diagnostics as
validation evidence. Subsequent checks copy the source intact.

## Candidate validation and limits

After publication, all candidate checks used the normal pinned public
path. No frozen override was needed. The standalone file passed without
diagnostics. `Full.lean` copied that file and appended scratch controls
and both `#print axioms` checks. It exited successfully without warnings.
Both results again list only `propext`, `Classical.choice` and `Quot.sound`.

* The mixed case preserves the contents at the actual intermediate heap
  up to the stamp update. The nested union admits both arbitrary frames
  and the final successful write. The two-cell witness and proof that the
  narrower frame is false both passed again.
* With the same mixed target, removing any one of the inclusion, worker
  frame, successful write or slot membership prevented closure. A reverse
  inclusion did not suffice. A frame ending at an unrelated heap could
  not replace the missing link. Closing the positive frame left the
  sibling inclusion to be proved separately.
* With the inclusion available only inside a conjunction, ordinary search
  failed. `heap_frame_steps` left exactly `edited ⊆ allowed`, checked by
  `guard_target` and discharged by projection. This is a diagnostic test,
  separate from the public proof.

One diagnostic limitation remains. In `Revised.lean`, introducing the
conjunction by `have`, clearing the original inclusion and running the
failure check followed by `heap_frame_steps` on the original goal gave
“expected a read, contents, disjointness or frame goal”. Passing the
conjunction directly in `Direct.lean` worked. Restating the same target
in a typed `have` after clearing in `Diagnostic.lean` also worked.
Clearing an unrelated hypothesis in the positive control succeeded.
These checks do not isolate a root cause. The public negative uses the
typed goal, so that diagnostic is unnecessary for the rejection.

The saving is choosing the chain, weakening and singleton rule from
evidence already in scope. Both manual terms were one line. There is
no line-count saving per frame and the public regression check adds
lines. Authors still supply the actual effects and their connected
endpoints, region containment and stamp membership, intermediate array,
legal index and alias equations. The frame does not establish the
worker's implementation, termination or a compiled resource bound.

## Isolating the target recognition failure

On the published connected-path candidate, `Raw.lean` logs the result
of `instantiateMVars (← getMainTarget)` at four points. Before `have`
the outer constructor is `Lean.Expr.app` and the absolute frame head
test succeeds. Immediately after `have` the same application is under
`Lean.Expr.mdata` with `noImplicitLambda = true`. The head test fails.
Neither `clear` nor `fail_if_success` changes that expression. The head
test on `e.consumeMData` succeeds. The ordinary pretty printer hides
the distinction.

`Recheck.lean` is the standalone recheck file in the client scratch
directory. It imports only `Complexity.Language.Heap.Automation`. It
fails at both tactic calls with the target recognition error. Neither
example needs clearing, failure interception, a type alias, a nested
goal or a write. The complete proof bodies are reproduced below.

```lean
namespace Complexity.Language.Examples.PhysicalFrames

example {a b : Heap} {s t : Set (Nat × Nat)}
    (edge : Heap.PreservesOutside s a b) (ok : s ⊆ t ∧ True) :
    Heap.PreservesOutside t a b := by
  have inc := ok.1
  heap_frame

example {a b : Heap} {s t : Set (Nat × Nat)}
    (edge : Heap.PreservesOutside s a b) (ok : s ⊆ t ∧ True) :
    Heap.PreservesOutside t a b := by
  have pending := ok
  heap_frame_steps
  guard_target = s ⊆ t
  exact pending.1

end Complexity.Language.Examples.PhysicalFrames
```

`Stripped.lean` passes both examples with one diagnostic intervention
immediately after each `have`. It uses `MVarId.change` with the same
instantiated target after `consumeMData`, then replaces the main goal
with the returned goal. Strict mode closes the first example and steps
leaves the exact subset in the second. This isolates outer metadata.
It requires no definition unfolding, syntax change or extra evidence.

In the tested source, `run` passes the annotated expression to
`isFrame`. Its absolute frame check uses `isAppOf` directly. The
`visit` function also fetches the target anew and passes it to
`steps`, which indexes the application with `appArg!`. A fix confined
to the top-level Boolean test would leave the latter access exposed.
Check the same boundary for recursive goal classification. This
investigation changed no public Lean code.

`Connected.lean` reran the saved full client suite and both axiom
checks on the connected-path candidate. It also supplied a disconnected
alternative ending at the requested heap after the real edge. Strict
search failed without exposed containment and steps selected exactly
the connected edge's inclusion. The file passed with the same three
standard axioms for each public result.

## Metadata regression after the fix

Directly prefixing either partial archive (`frozen` or `beforeMeta`)
hid the public package's `FrameRead.olean` and failed during import.
For the controlled comparison the scratch `metaPath` links public
dependencies and selects just `Heap/Automation.*` from the coordinator's
`beforeMeta` archive. The after checks use the normal public path.

Three placements were tested.

* `Prior.lean` named the union of the two patches inside `stampPair`.
  Only the next tactic failed on the old module. The new module passed
  and `Term.lean` showed the intermediate proof was used. This placement
  was dropped to retain the full unassisted chain in one tactic call.
* `BeforeConstructor.lean` projected `bounds.2` before `constructor`
  and used it for the sibling. This passed even on the old module,
  so it cannot detect this bug. Both guarded targets and the competing
  edge in `connectedPath` are unchanged in the final file.
* `BeforeRegion.lean` is the final public source. The anonymous example
  composes the worker-to-record and record-to-caller inclusions in a
  single `have`. Only the following `heap_frame` failed on the old module
  with the target recognition error at line 63. The byte-identical public
  file passed on the new module without diagnostics, including no unused
  hypothesis warning. No example-specific helper was needed.

`AfterRegion.lean` adds a scratch failure check immediately before
the inclusion is composed. Search fails without that fact and succeeds
afterwards. The two minimal reproducers and the full mutation controls
passed in the same run. The axiom reports for `stamp` and `stampPair`
still list `propext`, `Classical.choice` and `Quot.sound`. For
`connectedPath` they list only `propext` and `Quot.sound`. The earlier
metadata failure is resolved on this public build.
