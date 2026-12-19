# R29 revision C on the unchanged R27 direct proof

Neither run completed within 120 seconds. Both measurements cover the
whole module and exclude waiting for the shared lock.

| Untraced `Direct.lean` | Elapsed (s) | Peak RSS (KiB) | Timeout exit | Residual goals |
| --- | ---: | ---: | ---: | --- |
| [R27 recorded run](R27-replay.md#observations) | 127.01 | 2207360 | 124 | Unknown |
| R29 frozen revision C, one run | 126.32 | 2208412 | 124 | Unknown |

Revision C produced only the nonzero exit notice and the timing line.
Lean emitted no goals, heartbeat error or internal stop position.
Elapsed time includes process shutdown after the timeout signal. The
difference between these two elapsed times establishes no speedup.
Neither run isolates traversal, arithmetic, read evidence or kernel checking.
The fixed-cursor readiness proof remains unverified by this direct script.

## Measurement conditions

In the same pinned WSL scratch, `cmp` confirmed that the existing
`Direct.lean` matched the first Lean block in [the R27 report](R27-replay.md)
byte for byte. The proof still introduces `t ctrl e ok` and calls
`arena_path` on `ArenaReady e w limit 0 cursor cursor`.
`maxRecDepth 8192` and `maxHeartbeats 4000000` were unchanged.
There were no additional proof inputs, adapters or author interventions.
The archived proof and guard were not rerun.

```sh
cd "$HOME/complexity-loop-night/agents/r27-history"
rsync -a "$HOME/complexity-loop-night/driver28a/.lake/" .lake/
rsync -a "$HOME/complexity-loop-night/driver29c/.lake/" .lake/
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -f "elapsed=%e rss=%M exit=%x" \
  timeout 120s lean -j2 -o Direct.olean Direct.lean > direct29c.log 2>&1
```
