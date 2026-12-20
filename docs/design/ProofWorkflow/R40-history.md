# R40 replay of the R39 Final proof

**The old driver reproduced the kernel rejection. The frozen
[`ReadBound`](../../../Complexity/Computability/Ram/Compiler/Language/Arena/ReadBound.lean)
passed the same proof and axiom audit.** Both runs used byte-identical
copies of [Final](R39-history.md#final), including its two diagnostic
commands and the final `#print axioms`. No archived file was changed.

| Run | After path | After `try read_bound` | Exit | Wall s | User / system s | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| R39 Final, recorded | 29 | 7 | 1 | 49.66 | 56.27 / 1.15 | 2285968 |
| R40 old object | 29 | 7 | 1 | 45.44 | 52.78 / 0.97 | 2288948 |
| R40 frozen source | 29 | 7 | 0 | 38.34 | 43.78 / 0.72 | 2344800 |

## Kernel and audit

The old run reproduced the exact R39 error and produced no `Direct.olean`.

```text
Direct.lean:12:8: error: (kernel) unknown constant 'Complexity.Language.Examples.SuffixAutomaton.bodyReady._proof_1_110'
```

The unchanged audit queried
`Complexity.Language.Examples.SuffixAutomaton.bodyReady` in both runs.

* Old output was `[propext, Quot.sound, Complexity.Language.Examples.SuffixAutomaton.bodyReady]`.
  This includes the failed declaration itself. It supplies no checked proof.
* New output was `[propext, Classical.choice, Quot.sound]`. Lean wrote
  `Direct.olean`. The only warnings were `tactic does nothing` at
  `Direct.lean:21:2` and `26:2` for the two `all_goals run_tac` loggers.

The 36 ordered target messages matched across all three runs after renumbering
free variables by first occurrence. They cover 13 expressions over ten
loaded variables. Of the 29 initial obligations, `read_bound` discharged
22 plain bounds. The same six `v + 1 < 2^w` and one `4 * v < 2^w`
remained for the unchanged local `loaded` proof and `grind`. These seven
misses still exercise the fallback. Final contains no separate
`fail_if_success` or missing-premise test. The redundant-hint Late variant
was excluded.

This isolates a change in kernel acceptance with the same observed goals
and author work. The result is consistent with retaining declarations used
by completed side proofs. It does not identify which internal rollback lost
the old reference or test every failure path. Single wall times include the
whole module and audit, exclude lock waiting and do not establish a speedup.

## Procedure

The private `r27-history` scratch held the prior compiled object only.
I saved and byte-checked it under `r40/saved/` before running the old proof.
Both source copies matched `r39/Final/Direct.lean` before and after replay.
The proof body also matched the archived Markdown. The options remained
`maxRecDepth 8192` and `maxHeartbeats 4000000`. The original R39 logs and
the new `r40/{old,new}/trial.log` and `r40/build.log` remain separate.

Starting from the Windows library directory in WSL, use a fresh output
directory on the original cache. The following shows the order of checks.

```sh
set -eu
src="$PWD"
dst="$HOME/complexity-loop-night/agents/r27-history"
m=Complexity/Computability/Ram/Compiler/Language/Arena/ReadBound
cd "$dst"
mkdir r40
mkdir r40/saved r40/old r40/new
obj=".lake/build/lib/lean/$m.olean"
rsync -aR "$obj" r40/saved/
cmp "$obj" "r40/saved/$obj"
for trial in old new; do
  rsync -a r39/Final/Direct.lean "r40/$trial/"
  cmp r39/Final/Direct.lean "r40/$trial/Direct.lean"
done
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
locked_lean() {
  flock "$HOME/.complexity-loop-second.lock" /usr/bin/time \
    -f "elapsed=%e user=%U sys=%S rss=%M exit=%x" timeout 120s lean -j2 "$@"
}
old_status=0
(cd r40/old && locked_lean -o Direct.olean Direct.lean >trial.log 2>&1) || old_status=$?
test "$old_status" -eq 1
tail -6 r40/old/trial.log
(cd "$src" && rsync -aR "$m.lean" "$dst/")
cmp "$src/$m.lean" "$m.lean"
locked_lean -o "$obj" "$m.lean" >r40/build.log 2>&1
(cd r40/new && locked_lean -o Direct.olean Direct.lean >trial.log 2>&1)
tail -2 r40/new/trial.log
```

Only the public `ReadBound.lean` was synced from Windows. The timed compiler
reported exit 0 in 3.29 s with no Lean diagnostics. The enclosing shell
reported status 1. Before the new trial I checked the compiler log, the
source match and the nonempty output object differing from the saved one.
No other cache was overlaid or downstream module rebuilt.
