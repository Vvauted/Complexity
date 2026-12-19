# R28 independent read checks

## Phase one · 2026-12-20

The boundary author froze the following cases for the driver's public
`arena_path` from `Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic`.
The Lean source stays in the assigned private WSL scratch at
`docs/ComplexityDocs/Verification/ReadPredicate.lean` until the driver freezes.
There is no dependency on a separate read tactic.

All goals concern `PathReady` at symbolic width, limit, depth and cursor.
The read view and the two store views, as well as their indices, are
independent parameters. No disjointness or equal-address premise is supplied.
The common premises cover positive width and read-view length. Each negative
check removes its assumed certificate before requiring complete tactic closure
to fail. The harness proves only an identity and exports no readiness fact.

| Case | Evidence or missing link | Required |
| --- | --- | --- |
| current | Read callback on the final heap | Close |
| twoEdges | Entry callback and two bounded natural writes through the same intermediate heap | Close |
| mixed | Entry contents and element bounds, bounded natural write, then a Boolean write | Close |
| inProgram | Both natural writes and the read inside one source action, entry callback, lengths and payload bounds | Close |
| unbounded | Same action without a bound for its second payload | Leave open |
| broken | Second write starts at an unrelated heap | Leave open |
| stale | Natural replacement fits only at the next width, followed by a Boolean write | Leave open |
| unknown | Both payloads fit but neither write is known to hit and the old cell has no range | Leave open |
| exact | Old observation and all ranges available, unequal branch returns an unconstrained word | Leave open |
| missingFirst | Only the last of two possibly overlapping natural writes has a payload bound | Leave open |

The exact-value case permits a hit replacing the old word with another
representable word. The unequal branch is reachable in that situation.
The mixed pair checks that a type-preserving frame for the last edge cannot
repair an insufficient bound on the preceding edge.

## R27 baseline

The initial harness used anonymous examples. Lean exposed all section
hypotheses, including the current-heap callback. Only the in-program
positive failed, and broken, stale, unknown and missingFirst unexpectedly
closed. Named private theorems with the same explicit inclusion lists
isolated the contexts. The matrix and required outcomes above are unchanged.

In the isolated run, direct WSL Lean with one thread in the environment,
`-j2` and the shared nonblocking lock exited 1. The current control closed.
All six rejection guards passed. Lines 49, 54 and 59 (twoEdges, mixed and
inProgram) each left exactly the loaded word's `< 2 ^ w` obligation at the
read and again at return. Lean already derived the index bound and, in
the source action, both successful write equations and access bounds.
There were unused section variable warnings for the control and guards.
The negative checks measure tactic closure only. In particular, a failed
read check could mask the separate equality issue until transfer works.

No private range adapter or hand-written alias split was added. R27 would
still need the author to transport the entry range to the final heap and
make it available at both uses. After the driver freezes, replay the same
suite and check that only the three positive outcomes change. Keep the
entry observation, applicable payload bounds, actual write chain and
descriptor sizes explicit. Exact preservation needs independent evidence
such as a miss or an equal replacement. These checks supply neither
successful execution nor a cost bound.

## Frozen driver replay · 2026-12-20

Copied the driver28a Lake cache into the assigned private scratch. The
first direct Lean run on the isolated source above exited 0 with unused
section variable warnings. No driver defect surfaced.

| Check | R27 | Frozen R28 |
| --- | --- | --- |
| current | Closed | Closed |
| twoEdges, mixed, inProgram | Two open range goals each | All closed |
| Six rejection guards | All passed | All passed |

The [guide](../../ComplexityDocs/Verification/ReadPredicate.lean) writes
the same hypotheses as explicit binders. Underscores mark premises unused
in the final proof terms, including facts available to the failed tactic
attempts. No premise was dropped or added to those ten checks. The three
new successes use one `arena_path` each, with no private transport lemma,
intermediate read callback, alias split or arithmetic patch. The source
action also supplies the intermediate heaps automatically. In the two
standalone histories the author still provides both store equations.

An additional `read_bound` check derives two independent upper bounds on
one successful natural read. The payload premises occur in the opposite
order to the entry contracts. The next useful check would track the same
ranges across a helper call with an explicit heap effect and separately
reuse the helper's execution cost.

The final direct WSL Lean check under the shared lock exited 0 without
warnings. Scratch-only `#print axioms` on all eleven declarations reported
only `propext`, `Quot.sound` and, for the four transfer proofs,
`Classical.choice`. The six negative proofs certify the harness identities.
Their rejection evidence comes from the checked `fail_if_success` calls.
