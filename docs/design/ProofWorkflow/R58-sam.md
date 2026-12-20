# R58. Word safety at the suffix automaton extension

## Proof boundary

Use the actual `SAM.extend_loop1.Body` and `entry` from the compiled
sequence. Keep `Checks`, both theorem names, their signatures and the
existing recursion and heartbeat settings. The path pass is responsible
for following the given successful execution and checking its word ranges.
The caller remains responsible for the table invariant at entry and its
preservation across rounds.

## Integration

The main `SuffixAutomaton.bodyReady` exposes `entry` and
`view_symm_apply`, introduces the reached state, control, execution and
success proof, then calls

```lean
  with_observations [seen] => arena_path +reduceBindings
```

`Seen.contents` identifies the array on the entry heap. The path tactic
derives its size equality once. The room fact `4*(f+2) ≤ a.size` and the
bound `a[k] < a.size` still come from the invariant. The caller supplies
`last < f`, `b < 2`, `p ≤ f`, `q < f` and `4*xs.length+4 < 2^w`.
The author no longer assembles per-address bounds, a local lemma for every
loaded payload or a branch-by-branch tree of `Checks` constructors.
No new helper hides that work. The cursor is fixed and the theorem still
requires a successful path. It does not infer totality, table preservation
or a price.

`SuffixAutomatonPath` now imports `Machine.Ready` and its
`PathReplay.bodyReady` applies the main theorem directly. The main
module imports `Machine.Checks`, `Arena.PathTactic` and the observations
tactic. No dependency points back to the replay.

## Isolated validation

Used the pinned public WSL environment with `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-second.lock" lean -j2` separately for
each check under `~/complexity-loop-night/agents/r58-sam`. Putting a
partial `Examples` tree first in `LEAN_PATH` initially hid the public
`Machine.Checks` object. The main proof then compiled against the public
dependencies alone, writing its object to a private overlay. Public
dependencies were linked into that overlay so the replay loaded the
new main proof and could still resolve its imports. Both checks passed.
`#print axioms` for both `bodyReady` declarations reported only
`propext`, `Classical.choice` and `Quot.sound`. The compiled sequence
build remains with the coordinator.

## Narrow controls

In private scratch `Checks.lean` tested two statement obligations under
the same `Checks` judgment. Both introduce the actual execution and its
success proof. Splitting `Seen` in these controls allows one fact to be
removed without retaining the parent record.

- Reading cell zero and returning its value passed with the complete
  evidence. Removing `small`, `contents` or `width` separately made
  `arena_path +reduceBindings` followed by `all_goals done` fail. A
  known size and room cannot bound an arbitrary stored word.
- Returning the local value `f + 2` passed with the same evidence.
  Clearing `room` left the check incomplete despite the view and width.

Each rejection was guarded by `fail_if_success` before proving the intact
case. The locked run passed. The private `readWord` proof used only
`propext`, `Classical.choice` and `Quot.sound`. The private `nextRow`
proof used only `propext` and `Quot.sound`. No source program was added.
