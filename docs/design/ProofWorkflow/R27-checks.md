# R27 independent checks · 2026-12-20

## Plan and ownership

The boundary author selects and checks [the guide](../../ComplexityDocs/Verification/PathReady.lean)
against the pre-round library first. The coordinator owns traversal and
integration. Semantic rules, read transfer and the other client are separate.
Replay the statements after the public interface freezes. Keep the same
source fragments, program, budgets, execution indices and assumptions.
Use the actual execution for elimination and also test conditional readiness
before a concrete result exists.

The reference split is 25% heap and frames, 25% fact reuse, 20% calls and
costs, 15% control flow, 10% resource bounds and 5% diagnostics and docs.
This check focuses on reuse of execution evidence and word bounds because
the earlier workflow repeated arithmetic and read reasoning. No timing
quota or performance claim is attached to the split.

## Frozen matrix and pre-round observations

All widths, limits, depths, cursors, program tables and heaps are arbitrary.
The three private statement definitions specify the inputs to the checks.
There is no private readiness adapter.

| Fragment | Evidence held fixed | Pre-round result |
| --- | --- | --- |
| `scaled x y` | Returned execution and strict word bounds on both factors and their product | `arena_ready` closes. Clearing just the product blocks closure. Inversion proves that overflow excludes readiness. |
| `advance x y` | Returned execution and two operand bounds only | `arena_ready` leaves three true-arm obligations for 1, the sum and the returned sum. The author recovers the comparison from the evaluated guard and uses transitivity. |
| `fetch i` | Arbitrary control, success, descriptor length, contents at entry and all elements in range | Two readiness passes around an explicit `arena_read using obs, small`. No explicit bound on `i`. Check missing success and missing payload range separately. |
| `fetch i` after a store | Returned execution on `next`, length, old observation, element range, actual write and disjoint views | The entry observation alone fails at the new heap. Supply `obs.write_of_disjoint written apart` to the read step. Replay without separation before introducing the transported fact. |
| `fetch xs.length` | No hypotheses about the input | Prove both conditional readiness and absence of successful execution by the actual read index rule. This tests the logical gap independently of tactic failure. |
| Same-view overwrite | Successful write of a value at least the modulus and an array with all elements below it | `Heap.read_write` contradicts any such observation at the new heap. This store is external to the checked read fragment. |
| Allocate one cell then skip | Normal execution with identical requested cursors | Readiness is impossible by inversion. Check rejection even with the execution in context. |

The post-store positive proof needs a frame. An inability to infer a frame
does not itself prove that no weaker premise would suffice. In particular,
a range may survive some overlapping writes. The same-view overwrite and
the arithmetic overflow checks establish actual semantic exclusions.
The missing-range baseline uses `arena_ready` alone at the callback, so
that rejection measures the old tactic's reach only. Replay each removed
hypothesis against the complete new tactic.

## Validation

The pre-round module passed direct Lean in the pinned private WSL scratch
with the shared second lock, `LEAN_NUM_THREADS=1`, `lean -j2` and an explicit
olean output. The only import was
`Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange`.
No aggregate build or import change outside the guide. The first guarded
increment run exposed three goals. The checked baseline resolves all three
without strengthening the statement. The separate private `noSuccess`
lemma packages a counterexample, with no contribution to positive proofs.

For follow-up, distinguish an unsupported statement from a failed word
check in diagnostics. Check a store inside a sequence with a supplied
post-write observation to test continuation handling separately from
external frame transport. Calls, cost transfer, loop descent, representation
and launch capacity remain outside these probes.

## Frozen A replay

After the baseline, synchronized the coordinator's driver27a cached objects
into the private scratch. Replaced the guide's import with
`Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic`. No change
to any of the seven rows' claims, source statements or assumptions.
Names on the proofs allow individual axiom checks.

* The product proof still needs all three word bounds. The guarded increment
  now closes directly, removing guard conversion and all three manual checks.
* For the arbitrary-control read, one `arena_path` replaces two structural
  passes and the explicit observation selection. Added a separate `PathReady`
  check for that same read and applied it directly to `run` and `ok`.
  No private bridge is required for the original proofs.
* At the post-store read the author still supplies exactly one frame,
  `have fresh : ys.Contents next a := obs.write_of_disjoint written apart`.
  **A diagnostic issue** occurred directly after this line. The tactic
  reported “arena_path expects PathReady or a fixed-cursor ArenaReady goal”
  even though the displayed goal was `ArenaReady run w limit depth cursor cursor`.
  An inferred type for `fresh`, clearing the old observation or adding an
  explicit proof of successful return did not fix it. Restating the identical
  goal with `show` did. Investigate target recognition after local facts
  before changing any semantic rule. No cause established here.
* Negative checks demand complete closure with `done`. After removing
  product, success, element range or separation individually, restate the
  target before the probe to guard against the preceding diagnostic.
  All reject, including missing range in the conditional form and the
  one-cell allocation at unchanged cursor. The semantic exclusions remain
  proved independently. No fallback to the old tactics was necessary.

Direct Lean passed the replay with the same private scratch, settings and
lock as the baseline. Individual `#print axioms` checks reported only
`propext` and `Quot.sound` for scaledReady, overflowBlocks, advanceReady,
noSuccess and vacuous. The read proofs fetchReady, afterWriteReady,
fetchPath and applyFetchPath, plus stale and allocAdvances, also reported
`Classical.choice`. Removed only the diagnostic print commands after checking.
These checks concern the guide, without an umbrella or downstream build.

## Frozen B replay

Synced the driver27b cache into the same private WSL scratch and replayed
the guide with the same import, statements, hypotheses, budgets and lock.
Removed all six target restatements. After the disjoint write,
`have fresh : ys.Contents next a := obs.write_of_disjoint written apart`
now feeds `arena_path` directly. The A diagnostic did not recur.

Direct Lean passed all seven rows. The six complete-discharge probes
rejected the missing product, missing success, missing range in both forms,
missing separation and unchanged cursor after allocation. The eleven
individual axiom reports matched A. The final edit removed diagnostic
prints only. Authors still provide the frame and value bounds. This replay
checks the observed target-recognition failure and makes no broader claim
about arbitrary reducible or beta-wrapped goals.
