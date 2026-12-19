# R34 post-freeze archive checks

These are two historical comparisons, separate from the independent R34 trials.
I streamed complete Windows sources to Lean in the private R33 scratch after
overlaying the frozen R34 cache. No archived source, public client, tactic,
signature, hypothesis, cost or build option changed. The only extra import was
`Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs`.

## First results

| Target and replacement | Original lines → probe lines | New local names / projection steps | Remaining goals | Exit |
| --- | ---: | ---: | ---: | ---: |
| `Batch.push` launch, `by arena_launch` | 8 → 1 | 0 / 0 | 2 | 1 |
| `Rep.rooted`, `arena_launch` | 14 → 1 | 0 / 0 | 4 | 1 |
| Separate `Rep.rooted` trial with all four read equations | 14 → 5 | 4 / 4 | 0 | 0 |

Counts cover only the replaced proof lines. All three trials add zero premises
and zero helper declarations. The direct failures are not proof reductions.
The successful replacement saves nine body lines. The old four-line private
`validRead` stays in the source stream but has zero uses in either replacement.
There was no heartbeat increase. The default is 200,000 per declaration, with
zero overrides or timeouts. This is a limit, not measured consumption.

### Growing linked list

The first run stopped at `<stdin>:57:4`. The unchanged `obtain` already
exposes `seen`, `count` and `cursor`. Lean showed two derived facts,
`0 < w` and `ValueRooted s.heap m.root`. Capacity, the optional node range
and the rooted environment closed. Two projections from the original launch
are still needed, one per goal.

| Case | Goal | Available term |
| --- | --- | --- |
| `arguments.fitsValue` | `head < 2 ^ w` | `legal.1` |
| `arena` | `ArenaRep s.placement s.cursor limit s.heap s.entry` | `s.arena` |

The tactic did not extract a conjunct from `allowed` or project the arena
from the session state. I left both goals open in the recorded failed run.
The separate space transport `cursor ▸ legal.2`, object count, returned root,
representation and cursor updates remain the author's work. The unchanged
bound is `prependSteps` per call with at most two admitted frames.

### Four tree views

The target stayed `(rootArgs t h u).Rooted e`, with the original four buffers
and six scalars in `Beats.chmin_args`. The first run stopped at
`<stdin>:33:84`. In diagnostic order the four cases were
`rooted.rooted.rooted.valueRooted`, `rooted.rooted.valueRooted`,
`rooted.valueRooted` and `valueRooted`, asking for `t.sm.Rooted e`,
`t.cnt.Rooted e`, `t.snd.Rooted e` and `t.mx.Rooted e`. No scalar
root obligations remained.

The separate trial named `hmx`, `hsnd`, `hcnt` and `hsm` directly from
`r.row.mx`, `r.row.snd`, `r.row.cnt` and `r.row.sm`. These are successful
reads at index 1 in the same heap. All four projections are explicit author
work. The tactic handled the environment traversal and the read-to-root
implications without manual validity proofs. The original caller still
supplies separation, index and value bounds, width, capacity, actual arena,
positive caps and per-request `EnvFits`. The existing amortized and logarithmic
budgets in `Rep.sequence` are unchanged. Rootedness alone proves neither.

## Reproduction and axiom audit

Run the following in WSL Bash from the Windows working directory, entering
the standalone library immediately. The first two invocations are expected
to return 1. The shell records these statuses so the other checks can run.
No temporary Lean source or replacement olean is written.

```bash
set -eu
cd Complexity
src="$PWD"
dst="$HOME/complexity-loop-night/agents/r33-client"
cd "$dst"
rsync -a "$HOME/complexity-loop-night/driver34a/.lake/" .lake/
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
launch_import() {
  echo "import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs"
}
check_archive() {
  flock "$HOME/.complexity-loop-build.lock" lean -j2 --stdin
}
{
  launch_import
  sed '56,63c\    by arena_launch' "$src/Examples/Language/ArenaSeries.lean"
} | check_archive || echo "launch exit $?"

f="$src/Examples/Language/SegmentBeats/Sequence.lean"
{
  launch_import
  sed '33,46c\  arena_launch' "$f"
} | check_archive || echo "roots exit $?"

{
  launch_import
  head -n 32 "$f"
  for col in mx snd cnt sm; do echo "  have h$col := r.row.$col"; done
  echo '  arena_launch'
  tail -n +47 "$f"
  echo
  for th in rooted calls sequence; do
    echo "#print axioms Complexity.Examples.SegmentBeats.Rep.$th"
  done
} | check_archive

for f in ArenaSeries SegmentBeats/Sequence; do
  {
    launch_import
    cat "$src/Examples/Language/$f.lean"
    echo
    if [ "$f" = ArenaSeries ]; then
      ns=Language.Examples.LinkedList.Batch
      ths="push execute"
    else
      ns=Examples.SegmentBeats.Rep
      ths="rooted calls sequence"
    fi
    for th in $ths; do echo "#print axioms Complexity.$ns.$th"; done
    echo '#eval Lean.maxHeartbeats.get {}'
  } | check_archive
done
```

An initial baseline audit concatenated the two original modules. Lean rejected
the second import block at `<stdin>:99:0`. The separate baseline checks above
both passed. The original `Batch.push`, `Batch.execute`, `Rep.rooted`,
`Rep.calls` and `Rep.sequence` and the three tree theorems in the four-read
trial each reported exactly `propext`, `Classical.choice` and `Quot.sound`.
Neither failed one-line replacement is counted as an audited proof.
