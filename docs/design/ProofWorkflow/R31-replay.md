# R31 · independent replay of the frozen arithmetic archive

The comparison uses exactly the three [R29 revision C](R29-arithmetic.md#c--iterative-worklist)
runs. P15 and P7 have 46 and 22 dependent primitives. G15 checks the same
46 operations after clearing `room` inside `fail_if_success`, then proves
the full claim. The operand, literal and product bounds stay in scope.
No new case, proof fallback or limit adjustment. The C measurements below
are historical. All new runs use driver31a. Reversing the sole tactic
substitution in each separate copy reproduced its frozen input byte for
byte. Both invocations in G15 use the same tactic variant.

## Results

Wall seconds are trace off / on. Both modes gave the same outcome on
each input. C reached maximum recursion depth in simp on P15 and inside
the G15 guard. All six R31 invocations exited 0 with no residual goals,
errors or timeouts. Lean warned that the final `done` had nothing to do.
No intervention or rerun.

| Run | C seconds | C outcome | R31 seconds | R31 outcome |
|---|---:|---|---:|---|
| P15 | 36.37 / 37.44 | depth | 19.64 / 12.64 | pass |
| G15 | 18.74 / 14.84 | depth | 14.69 / 26.52 | guard and proof pass |
| P7 | 9.88 / 9.14 | pass | 9.33 / 7.31 | pass |

Group the traced `[Complexity.arenaPath]` lines by label. Entries below
give inclusive raw `ticks=` sum / event count. A third count on elementary
and arithmetic is the number with `goals=0`. Apply labels are abbreviated.
The new **binding** label appeared in every traced module. G15 includes
both attempts. Separately, `#count_heartbeats` reported 302 for the
46-operation definition, 153 for the 22-operation definition and 159 / 177
for each theorem command. These readings use different units.

| Phase | P15 | G15 | P7 |
|---|---:|---:|---:|
| prepare | 522867/1 | 1043096/2 | 522737/1 |
| dispatch | 1591/47 | 2960/94 | 943/23 |
| binding | 5905472/47 | 11781947/94 | 1714335/23 |
| letPrim | 247400/46 | 494433/92 | 87256/22 |
| ret | 7518/1 | 15039/2 | 3998/1 |
| assumption | 1789697/47 | 3415452/94 | 893755/23 |
| boolean | 746976/47 | 1490694/94 | 390081/23 |
| normalize | 6936431/47 | 13862913/94 | 1856852/23 |
| split | 559515/47 | 1118280/94 | 265393/23 |
| elementary | 8593690/139/49 | 14456731/278/98 | 3936004/67/25 |
| arithmetic | 55448991/90/90 | 58763052/180/90 | 15240537/42/42 |
| history | – | 47447/90 | – |

Splitting G15 at its second prepare event shows one return in each pass.
Without `room`, all 90 arithmetic events and the 90 subsequent history
checks reported one goal remaining apiece. With `room`, all 90 arithmetic
events closed. The guard catches failure and suppresses goal text, so
these are observed open leaves, not a count of distinct propositions.
The author still supplies the range evidence.

On P7, which closed in both versions, R31 binding plus normalization
used 3,571,187 ticks versus 8,257,442 for C normalization. Both closed
42 arithmetic leaves. C's incomplete P15 and G15 runs provide no
completed-proof timing comparison. Single trials do not establish
a general speedup.

## Reproduction

From the original private scratch with frozen Lean files, once per module
and trace mode. Elapsed seconds exclude waiting for the shared lock.
The trace copies already scope `trace.Complexity.arenaPath` to the theorem.

```bash
mkdir R31Archive
for m in ArithP15 ArithG15 ArithP7; do
  for prefix in "" Trace; do
    a=$prefix$m
    sed 's/arena_path/arena_path +reduceBindings/g' "$a.lean" > "R31Archive/$a.lean"
    sed 's/arena_path +reduceBindings/arena_path/g' "R31Archive/$a.lean" | cmp - "$a.lean"
    grep arena_path "R31Archive/$a.lean"
  done
done
rsync -a "$HOME/complexity-loop-night/driver31a/.lake/" .lake/
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean/R31Archive
for m in ArithP15 ArithG15 ArithP7; do
  for prefix in "" Trace; do
    a=R31Archive/$prefix$m
    status=0
    flock "$HOME/.complexity-loop-build.lock" /usr/bin/time -f %e -o "$a.time" timeout -k 1s 50s lean -j2 -o ".lake/build/lib/lean/$a.olean" "$a.lean" >"$a.log" 2>&1 || status=$?
    echo "$a $status $(tail -1 "$a.time")"
    grep -E "heartbeats|error:|maximum recursion|^⊢" "$a.log" | head -7
  done
done
```
