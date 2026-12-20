# R36 post-freeze replay of the two R34 failures

Both complete modules passed on the first attempt. There was no R36 failure,
retry, budget increase or tuning. These are historical replays of
[R34-history](R34-history.md), separate from independent trials.

## Changes and counts

I kept the R34 `LaunchInputs` import, added
`Complexity.Language.Tactic.Observations` and wrapped the existing
`arena_launch` at exactly the two failed sites. Both sets of binder names
matched. Only the stdin streams changed. The diagnostic commands after each
module query axioms and the default heartbeat limit.

| Replaced proof | First R34 failure | R36 hint expressions | New local names / projection commands | New private adapters | R36 residual goals / exit |
| --- | --- | ---: | ---: | ---: | ---: |
| `Batch.push` launch | 2 goals at `<stdin>:57:4` | 2 (`legal`, `s`) | 0 / 0 | 0 | 0 / 0 |
| `Rep.rooted` body | 4 goals at `<stdin>:33:84` | 1 (`r.row`) | 0 / 0 | 0 | 0 / 0 |

Counts cover the replaced lines only. There are no new premises. One hint
expression, `r.row`, is itself a field projection.

## Strongest recorded comparisons

**Linked list.** The frozen checked launch used eight lines. R34's bare
one-line attempt left `head < 2 ^ w` and
`ArenaRep s.placement s.cursor limit s.heap s.entry`. R34 identified the
existing terms `legal.1` and `s.arena` but did not check a shorter completed
launch using them. Against that near miss, the R36 line
`by with_observations [legal, s] => arena_launch` still asks the author to
select two inputs. It removes the need to specify those two fields.
The surrounding `obtain ⟨seen, count, cursor⟩ := initial` stays. The author
still passes `cursor ▸ legal.2` to `prepend_execute`, identifies the fresh
root, updates the representation, object count and cursor, and uses the
measured step bound. The charge remains `prependSteps` with at most two
admitted frames per call.

**Tree views.** R34's bare attempt left `t.sm.Rooted e`, `t.cnt.Rooted e`,
`t.snd.Rooted e` and `t.mx.Rooted e`. The strongest checked R34 body was
five lines, already shorter than the original fourteen. It named `hmx`,
`hsnd`, `hcnt` and `hsm` from four `r.row` read projections before calling
`arena_launch`. The one-line `with_observations [r.row] => arena_launch`
saves four commands against that baseline. The caller still selects the
nested row. The original private `validRead` declaration remains unused by
the replacement. The target is exactly `(rootArgs t h u).Rooted e` with
four buffers and six scalars. Separation, index and value bounds, width,
capacity, arena, positive caps and per-request `EnvFits` remain in the
caller. Neither resource bound in `Rep.sequence` changed.

## Verification

The two exit codes were zero. The replayed `Batch.push`, `Batch.execute`,
`Rep.rooted`, `Rep.calls` and `Rep.sequence` each reported exactly
`propext`, `Classical.choice` and `Quot.sound`. Both processes reported
the default heartbeat limit of 200,000. This measures the configured limit
only. The gain is in supplying existing evidence to the tactic. The claims
and underlying safety obligations are unchanged.

The following WSL Bash script reproduces both checks sequentially from the
Windows working directory. It overlays the two caches in order and reads
the full Windows sources without writing a replacement module.

```bash
set -eu
cd Complexity
src="$PWD"
dst="$HOME/complexity-loop-night/agents/r33-client"
cd "$dst"
rsync -a "$HOME/complexity-loop-night/driver34b/.lake/" .lake/
rsync -a "$HOME/complexity-loop-night/driver36a/.lake/" .lake/
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
launch_import() {
  echo "import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs"
  echo "import Complexity.Language.Tactic.Observations"
}
check_archive() {
  flock "$HOME/.complexity-loop-build.lock" lean -j2 --stdin
}
{
  launch_import
  sed '56,63c\    by with_observations [legal, s] => arena_launch' "$src/Examples/Language/ArenaSeries.lean"
  echo
  for th in push execute; do
    echo "#print axioms Complexity.Language.Examples.LinkedList.Batch.$th"
  done
  echo '#eval Lean.maxHeartbeats.get {}'
} | check_archive && echo "launch exit 0" || echo "launch exit $?"
f="$src/Examples/Language/SegmentBeats/Sequence.lean"
{
  launch_import
  sed '33,46c\  with_observations [r.row] => arena_launch' "$f"
  echo
  for th in rooted calls sequence; do
    echo "#print axioms Complexity.Examples.SegmentBeats.Rep.$th"
  done
  echo '#eval Lean.maxHeartbeats.get {}'
} | check_archive && echo "roots exit 0" || echo "roots exit $?"
```
