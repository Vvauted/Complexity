# R44 tree transfer

## Scope and method

The 25/25/20/15/10/5 reference prioritizes physical frames and reuse of
execution evidence here. This trial changes no library, program or archived
proof. I copied the left and right sources to the isolated WSL directory
`~/complexity-loop-night/agents/r44-tree`. Each left experiment re-elaborates
the whole `AccessResult.zig_zig_left` proof under a fresh name, including
both outcomes, with the original statement. Imports are
`Examples.Language.Splay.CorrectnessBasic` and
`Complexity.Language.Heap.Automation`. No use of the branch theorem,
extra private Lean declarations or generated proof obligations outside the
counted bodies. Scratch scripts only assemble and count the variants.

I counted nonblank body lines after the statement's `:= by` and characters
after trimming each line, excluding the declaration, docs and axiom check.
The archived zig-zig and zig-zag counts are 81 and 82 on the left, 90 and
86 on the right, totaling 339. The right inclusion uses append-right and
cons membership. Both zig-zags widen in the empty case. In the nonempty
case they transport a child rotation before replacing the parent link,
then transport the whole-tree rotation. These are two distinct supports.

## Frozen baseline at 7146672

| Full left-left proof | Lines | Characters |
| --- | ---: | ---: |
| Archive, lines 36–116 | 81 | 3960 |
| Direct inferred `mono` and `trans`, first pair shared | 73 | 3657 |
| Old `heap_frame`, widen child and rewrite both rotations in place | 75 | 3649 |
| Old tactic, recursive edge and explicit store membership | 77 | 3772 |
| Old tactic, explicit singleton union and `Set.union_subset` | 81 | 4046 |

The first two alternatives use the existing `Rep.replace_left_after`
contract. It already composes the recursive frame with the real store
using child inclusion and `left_mem_linkCells` in
`Complexity/Language/Heap/Tree/Update.lean`. The proof still uses
`rebuild_left` and both `rotateRight_rep` applications. The last two
alternatives clear the child frame **after** rebuilding and independently
reconstruct its effect for the conclusion. They include that extra work.
The union contains the recursive link cells and the physical left field
at y. Its constituents need no disjointness for widening.

Three frame edges run from heap to afterUpdate, afterFirst and finish,
with the last absent on the empty path. The first covers afterRecursive.
The three distinct support facts are child inclusion from inorder append,
first equality from `sameInorder`, and second equality from
`sameAfterFirst`. The latter uses rotation invariance and transitivity.
Raw store replay instead needs inner inclusion and physical field
membership (or singleton inclusion) plus both equalities. The original
three pairwise buffer separation hypotheses, unique inorder, represented
reads, query inequalities and recursive evidence remain in every variant.

Each Lean run used the shared pinned `lake env printenv LEAN_PATH`,
`LEAN_NUM_THREADS=1` and exclusive `~/.complexity-loop-second.lock`
with `lean -j2`. Before publication I saved `Probe.lean`, `Manual.lean`,
`Old.lean`, `Explicit.lean`, `New.lean` and their reports. The first
inline failure guard swallowed its fallback, leaving both goals open
(`baseline.log`). Separate lines and `fail_if_success (solve | heap_frame)`
confirmed both failures before explicit closure (`probe.log`).
`manual.log`, `old.log` and `explicit.log` also passed. Every successful
`#print axioms` returned only `propext`, `Classical.choice`, `Quot.sound`.
The unchanged prospective probes in `initial.log` failed at both endpoints
for ordinary and explicit hints. Steps left a store membership and a frame
to afterRecursive on the empty path, and the entire final frame otherwise.
Failed elaborations do not count as axiom checks.

## Transfer and controls

The normal public path supplied the candidate. The second full branch
is `zig_zag_right` with its original imports including `RotationTree`,
plus heap automation. Its child rotation feeds a parent replacement
before the whole-tree rotation. No proof imports either branch.

| Complete proof | Lines | Characters |
| --- | ---: | ---: |
| Left-left, rewrite in place and share the first composition | 73 | 3560 |
| Left-left, local inclusion and two equalities, ordinary | 74 | 3673 |
| Same facts with `heap_frame_steps` | 74 | 3685 |
| Left-left, repeat explicit `using` terms at the two exits | 78 | 3884 |
| Left-left, store membership | 76 | 3792 |
| Left-left, explicit union edge | 80 | 4044 |
| Left-left, tactic also builds the union edge | 79 | 3956 |
| Right-left, direct inclusion and two rewrites | 75 | 3868 |
| Right-left, local inclusion and two equalities, ordinary | 76 | 3956 |

`Best.lean` checked the tighter handwritten comparisons. Splitting a long
line in each added one line relative to `shared.log` and `retry.log`.
On the right, simplification with the member alone left a disjunction
(`right.log`). Explicit append and cons membership closed it. The
candidate removes the explicit composition order and uses equality as
inclusion. Writing out the buffers and the two trees in local facts
costs more here than contextual inference in the direct proof. The old
75-line left tactic comparison saves only one line with widening.
No helper has been moved out of the count.

In `Final.lean` removing the child inclusion blocks both exits. Removing
either footprint equality separately blocks the nonempty exit. My first
negative for the empty exit was wrong (`verified.log`). After substituting
the empty tree the first two whole-tree supports are definitionally equal.
Clearing that equality succeeds there. In the residual check I cleared
the raw write locally to isolate the supplied child edge, retained both
rotation equalities and withheld the inclusion. The revised steps tactic
left precisely the inclusion discharged by `linkCells_mono` and append
membership on each path. Neither the statement nor execution changed.

An additional diagnostic exposed a syntactic limitation. Inside the
final tuple's inline `by`, adding `have sub` immediately before
`heap_frame` failed with “expected a read, contents, disjointness or
frame goal” even without a preceding failure guard (`transfer.log`,
`diagnose.log`, `local.log`). The first diagnostic printer needed
qualification (`both.log`). `Lean.logInfo` in `Info.lean` showed an
outer `noImplicitLambda` metadata node around the physical frame.
`change Heap.PreservesOutside _ _ _` before dispatch fixes both goals
(`info.log`). This extra line per exit belongs only to that diagnostic
variant. The ordinary trial introduces the facts before the tuple.

After publication of the connected-path revision I reran the combined
`All.lean` under the same lock on the normal public path. Exit status
was zero. All 12 declarations in `all.log` printed exactly `propext`,
`Classical.choice` and `Quot.sound`. They include both handwritten
comparisons, both automated branches, the missing-premise controls,
the residual check and the explicit metadata workaround.

## Recommendation

Keep the automation local to matching real heap endpoints and composing
supplied edges via reflexivity, directed inclusion, either orientation
of equality and explicit unions. Strip outer expression metadata when
classifying goals, including recursive dispatch. Test that independently
on a plain frame inside a tuple. Avoid unfolding representation predicates.

In the archived left-left proof, 12 lines declare widened or transported
frames and two use them. The direct proof needs only four setup lines
and two uses. The larger repeated duties are turning inorder preservation
into uniqueness and footprint equality at each intermediate model, and
rewriting focus and depth along the same descent (lines 107–115 alone
occupy nine lines). For future independent consumers, first test whether
an existing representation contract can expose its proved footprint
equality and invariant transport alongside the reached heap. Let the
caller supply the mathematical preservation law once. Require separate
evidence for changed supports, actual writes and sibling separation.
Leave search mathematics, branch choice and rotation semantics to the
author. This trial gives no basis for a new program-specific rule or
for claiming a reduction in whole-proof size over direct composition.
