# R31 archive replay with reduced bindings

The frozen R31 driver reported **163 unsolved goals** at `Direct.lean:14:62`.
All were word bounds. The archived R29 run timed out without reporting goals.

| Single untraced run | Wall (s) | Peak RSS (KiB) | Exit | Result |
| --- | ---: | ---: | ---: | --- |
| R29 C, `arena_path` | 126.32 | 2208412 | 124 | Timeout, residual count unknown |
| R31 A, `arena_path +reduceBindings` | 86.04 | 2267384 | 1 | Unsolved goals |

R31 used 84.22 s of user CPU and 4.10 s of system CPU. Timing covers
the whole Lean invocation, excluding the lock queue. R29 elapsed time
includes shutdown after the 120 s limit. The runs used different driver
revisions. This single comparison cannot isolate the option's effect,
locate the earlier bottleneck or establish a speedup for a completed proof.

## All printed obligations

Every target has the form `expression < 2 ^ w`. Counts include repetitions
across different local contexts. The tables abbreviate the printed
`locals.get` projections using the [entry coordinates](../../../Examples/Language/SuffixAutomaton/Machine/Entry.lean).
They group the diagnostic without adding any facts to Lean.

| Entry expressions in order | Counts in order | Total |
| --- | --- | ---: |
| `xs.length` | 21 | 21 |
| `q`, `p`, `last`, `f`, `b` | 2, 10, 2, 12, 4 | 30 |
| `f+1`, `f+2` | 13, 4 | 17 |
| `4*last` | 1 | 1 |
| `4*p`, `4*p+1`, `4*p+2`, `4*p+2+b` | 13, 2, 8, 4 | 27 |
| `4*f`, `4*f+1` | 7, 3 | 10 |
| `4*(f+1)`, `4*(f+1)+1`, `4*(f+1)+2`, `4*(f+1)+3` | 7, 1, 1, 1 | 10 |

For the remaining 47 targets, `v` denotes the value in the corresponding
successful read equation. In the last row, `d` is the earlier value read
at `4*p+2+b` in that context.

| Read index | Expressions in order | Counts in order | Total |
| --- | --- | --- | ---: |
| `4*last` | `v`, `v+1` | 2, 2 | 4 |
| `4*p` | `v`, `v+1` | 3, 4 | 7 |
| `4*p+1` | `v` | 4 | 4 |
| `4*p+2+b` | `v`, `4*v`, `4*v+1`, `4*v+2`, `4*v+3` | 11, 9, 2, 1, 1 | 24 |
| `4*d`, `4*d+1`, `4*d+2`, `4*d+3` | `v` at each index | 2 each | 8 |

The 116 entry targets involve projections and arithmetic using the supplied
ranges, including room from the table invariant. Loaded values also need
the link between the actual read, observed contents and the table's
small-entry property. The diagnostic shows which checks remained open.
It does not say which internal step failed to discharge them.

## Procedure

In the pinned `r27-history` WSL scratch, `cmp` confirmed that the archived
`Direct.lean` matched the [R27 source block](R27-replay.md) used in R29.
The frozen input below was staged separately as `r31a/Direct.lean`.
Removing ` +reduceBindings` on line 16 reproduced the archive byte for byte.
Only the R31 trial ran. No guard, extra proof facts, tracing or retries.

```sh
rsync -a "$HOME/complexity-loop-night/driver31a/.lake/" .lake/
sed "16s/^  arena_path +reduceBindings$/  arena_path/" r31a/Direct.lean | cmp - Direct.lean
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd r31a
flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -f "elapsed=%e user=%U sys=%S rss=%M exit=%x" \
  timeout 120s lean -j2 -o Direct.olean Direct.lean > direct31a.log 2>&1
```

## Frozen input

The comparison uses the [R29 direct trial](R29-replay.md) as recorded.
The only source change is the option on the tactic at line 16.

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
  arena_path +reduceBindings

end Complexity.Language.Examples.SuffixAutomaton
```
