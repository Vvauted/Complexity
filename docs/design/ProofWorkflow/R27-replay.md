# R27 replay of the suffix automaton round

The control is the complete [archived module](../../../Examples/Language/SuffixAutomaton/Machine/Ready.lean).
The direct probe below keeps the declaration and options. Only the tactic
import and the proof change. Introducing the four binders of `Checks` exposes
`ArenaReady e w limit 0 cursor cursor` with the existing success witness `ok`.

```lean
import Examples.Language.SuffixAutomaton.Machine.Checks
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem bodyReady {xs : Buffer .nat} {last f b p q w limit cursor : Nat} {h : Heap}
    {a : Table} (seen : Seen xs f a h) (old : last < f) (binary : b < 2)
    (pos : p ≤ f) (target : q < f) (width : 4*xs.length+4 < 2^w)
    : Checks w limit cursor Body (entry xs last f b p q h) := by
  intro t ctrl e ok
  arena_path

end Complexity.Language.Examples.SuffixAutomaton
```

## Reproduction

Use the pinned WSL scratch with the example dependencies cached. Copy the
archived file with its relative path and run it first. Then run
`rsync -a "$HOME/complexity-loop-night/driver27a/.lake/" .lake/` in the
scratch to overlay the three frozen modules. Save the block above as
`Direct.lean`. For `Guard.lean`, keep the block through the introduction,
append the two lines below, then append the complete original proof from
`  have room := seen.room` through the namespace end.

```lean
  fail_if_success (arena_path; done)
  revert t ctrl e ok
```

Run each module separately from the scratch root, setting `m` first to
`Examples/Language/SuffixAutomaton/Machine/Ready`, then `Direct`, then
`Guard`. For the two probes use `out="$m.olean"` in place of the cache path.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
out=".lake/build/lib/lean/$m.olean"
mkdir -p "$(dirname "$out")"
flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -f 'elapsed=%e rss=%M exit=%x' \
  timeout 120s lean -j2 -o "$out" "$m.lean"
```

## Observations

Single whole-module measurements exclude queue time. Elapsed time includes
waiting for process exit after the timeout signal.

| Run | Seconds | Peak RSS (KiB) | Exit |
| --- | ---: | ---: | ---: |
| Archived proof | 13.00 | 2191768 | 0 |
| Direct | 127.01 | 2207360 | 124 |
| Guard plus archived proof | 95.61 | 2302584 | 0 |

The direct run printed only `Command exited with non-zero status 124`
and the timing line. The last identifiable source position is
`Direct.lean:16` (`arena_path`). Lean reported no internal position,
heartbeat exhaustion or residual goals. The guard passed silently, so
`arena_path; done` failed to close the goal in that run and the original
proof checked after reverting the binders. The guard suppresses the inner
failure. It cannot distinguish open obligations from a tactic error.
The two probes have different failure handling and the guarded time includes
the fallback proof. Neither timing isolates the tactic.

## Author work

The algorithm supplies the table invariant, room, bounds on state indices,
binary input and the width inequality. The archived proof connects a read
on the observed heap to a small table entry via
`seen.contents.getElem_of_read` and `seen.small`. Successful indexing alone
does not bound the loaded value. The derived offset inequalities and
transmission of those facts through the typed statement are mechanical.
The control contains 23 one-line `by omega` proofs and 93 explicit
`Checks` rule applications (57 binds, 7 branches, 10 loads, 11 saves,
4 updates and 4 finishes). These are static proof counts, independent of
which branch runs.

The probes add zero private adapters. No reduction in checked author work
was demonstrated. A useful next measurement would expose the last completed
generic rule and the time spent on local arithmetic versus traversal on an
independent branching client. This replay gives no basis for selecting a
particular bottleneck.
