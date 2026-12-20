# R45 left recursive cases

## Design and baseline

The coordinator owns the public API and shared builds. This check owns
the two left descents in `CorrectnessLeft.lean`. The 25/25/20/15/10/5
priorities put frames, evidence reuse and call composition first. Both
cases already have execution and search proofs. Keep those arguments and
test whether one conserved inorder can carry representation, uniqueness
and the physical frame through different sequences of actual writes.

R44 measured a 73-line direct left-left proof at 7146672. The updated
public path was already published before my first Lean check. I saved
the unchanged Windows source as `archive.txt` and checked each old
declaration alone before trying the new API. This is a source baseline
on the updated dependencies. No pre-publication run is claimed.

## Complete comparison

Body entries give nonblank lines and characters with each line trimmed.
Whole files include all comments, imports, declarations, proofs and
namespace lines. Scratch inspection commands are excluded.

| Client | zig_zig_left | zig_zag_left | Physical lines | Nonblank | Characters |
| --- | ---: | ---: | ---: | ---: | ---: |
| Archived | 81 / 3960 | 82 / 4182 | 213 | 204 | 10249 |
| Direct | 71 / 3544 | 73 / 3802 | 194 | 185 | 9453 |
| Change | 55 / 2885 | 59 / 3148 | 165 | 156 | 8183 |

The first direct trial (`Manual.lean`, 73 / 3592) widens with
`Tree.inorder_left_subset`, rewrites rotation supports in place and
shares the first composition. `DirectLeft.lean` also shares the read
of `root next` before splitting. Both the direct and migrated proofs
simplify that read alongside the call and update. `DirectRight.lean`
uses direct widening on the empty exit and in-place rewrites for both
rotation supports. The direct file total substitutes these independently
checked bodies into the original file once. No helper declarations,
private adapters or extra client files in any variant. The extra public
import costs one line. The net client saving against direct is 29 lines
and 1270 trimmed characters. Shared library implementation costs belong
to the central API review.

## What the caller still proves

Each client packages the recursive representation, trace equality and
frame in two lines. Replacement supplies a real write and the changed
parent. Rebuilding without writing uses root equality by reduction.
Neither caller proves append containment, rewrites link sets or derives
parent inorder equalities. The left-left case transports uniqueness
with `nodup` and then `preserve List.Nodup`. The first rotation retains
the intermediate heap used for the second rotation. The left-right
case uses `Change.replace_left` explicitly on the generic result of
child composition. Both double rotations finish with `trans` applied
to the representation, inorder rotation theorem and frame, followed by
`.frame`. The empty left-right case needs only frame transitivity after
substitution. No representation adjustment or final-frame lemma.

Authors still supply the three separation facts, initial uniqueness,
child uniqueness, reads, query comparisons, recursive evidence, rotation
contracts, source evaluation and the original focus and depth arguments.
The effect relation supplies no execution or resource conclusion.

## Validation and failures

The initial sandbox WSL probe returned access denied. Escalated WSL
confirmed the inherited parent directory. All probes ran under
`~/complexity-loop-night/agents/r45-left` with the shared pinned
`lake env printenv LEAN_PATH`, `LEAN_NUM_THREADS=1` and sequential
`flock "$HOME/.complexity-loop-build.lock" lean -j2 FILE.lean`.
Each check saved a matching log. No shared build or source edit.

* `zig_zig_left.lean` and `zig_zag_left.lean` passed separately,
  as did all three direct trials. All import only `CorrectnessBasic`
  from the splay examples. No migrated proof imports a prior case.
* `Candidate.lean` passed for both original names. `counts.py` compared
  declaration text through `:= by` with the archive and checked that
  removing the two axiom commands reproduces the final Windows copy
  after newline normalization. That copy also passed as `Final.lean`.
* `Controls.lean` passed four `fail_if_success` checks. Removing the
  recursive frame from assumption lookup fails in each case. Removing
  left/right separation from lookup fails for the left-left rebuild.
  Composing the second rotation directly after rebuilding skips the
  first heap and model and fails. These test the specific attempted
  applications, without claiming logical independence of the premises.
* Every `#print axioms` in the old, direct, candidate and control runs
  reported only `propext`, `Classical.choice` and `Quot.sound`.
  No positive Lean trial failed. Integration builds remain with the
  coordinator.
