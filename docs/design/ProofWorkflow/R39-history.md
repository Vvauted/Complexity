# R39 archive diagnostic for the suffix automaton

**The existing early interface closed the archived theorem.** After restoring
the input coordinates, two selected terms supplied the four facts the checker
needed. The single final solver also passed. It introduced the same local
read lemma at 29 leaves. This example supports exposing the stronger bound
when the read succeeds. It gives little reason to add a general callback.

## Results

| Trial | After path | After late `read_bound` | Module outcome | Wall s | User / system s | Peak RSS KiB |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| [R31 archive](R31-history.md), recorded only | 163 | — | 1, open goals | 86.04 | 84.22 / 4.10 | 2267384 |
| Early | 0 | — | 0, checked | 55.09 | 60.57 / 1.49 | 2307688 |
| Late | 29 | 7 | 1, tactic and kernel errors | 41.51 | 48.48 / 1.05 | 2271664 |
| Final | 29 | 7 | 1, kernel error | 49.66 | 56.27 / 1.15 | 2285968 |
| Single | 29 | — | 0, checked after `grind` | 52.51 | 58.27 / 1.09 | 2319392 |

Both checked declarations reported exactly `propext`, `Classical.choice`
and `Quot.sound`. Single also received an unused-tactic warning for the
counting command. The two passing runs have similar whole-module times.
Each ran once, with different diagnostics. R31 also used an older cache.
These observations cannot establish a speedup or price a particular phase.

**Failures retained.** Late reported `redundant parameter 'loaded'` at
`Direct.lean:32:18` seven times because `grind` already uses local hypotheses.
Late and Final both reported the kernel error `unknown constant` at
`Direct.lean:12:8` for
`Complexity.Language.Examples.SuffixAutomaton.bodyReady._proof_1_110`.
Final removed the redundant argument and printed leaf targets. It had no
other error. Its apparent progress through 22 leaves is an elaboration
observation only. Single omitted the intermediate `try read_bound` and
used the local lemma on every leaf. The rejection disappeared. This
comparison does not isolate which step created the missing reference.
Neither failed declaration counts as a proof.

## Evidence and timing of reuse

* The two extra inputs to `simp only` are one application definition and
  one generated equation. No hand-built environments, additional hypotheses
  or changes to the execution, program or width are involved. All R39 runs
  also exposed room and size before traversal. Their combined effect left
  no entry-coordinate targets. R31 had 116 such targets and 47 involving
  reads. There was no separate unfolding-only run.
* Early selected `seen` and `seen.contents.size_eq`. The first exposes
  [three fields](../../../Examples/Language/SuffixAutomaton/Machine/Table.lean)
  including the universally quantified `small`. The second supplies the
  size equality from the nested observation. This took zero named local
  projections, zero private helpers and no final solver.
* The other runs wrote four projection commands. Two ran before traversal,
  two inside `all_goals` on 29 leaves. All used one four-line local
  adapter `loaded`, elaborated seven times in Late and Final and 29 times
  in Single. There were no new top-level helper declarations. A direct
  four-projection script with **all** fields available early was not timed.

The Final diagnostic printed the following complete breakdown. Distinct
expressions here retain the identity of the loaded variable within this run.

| Target | Occurrences | Different loaded variables | After `try read_bound` |
| --- | ---: | ---: | ---: |
| `v < 2^w` | 22 | 10 | 0 |
| `v+1 < 2^w` | 6 | 2 | 6 |
| `4*v < 2^w` | 1 | 1 | 1 |

That gives 13 distinct expressions over ten read binders. The other 16
occurrences can have different branch or store hypotheses. For example,
the [program](../../../Examples/Language/SuffixAutomaton/Program.lean)
reads `4*p+2+b` separately in the zero-target and redirect arms. Those are
different witnesses. The length read at `4*p`, by contrast, supplies the
same variable to the comparison and the subsequent clone arm. Static
leaf counts do not count operations on a single execution.

The first valid point for reuse is the successful read equation on its
actual heap, before the value check and continuation split. At this point
[`ReadFacts.deriveAll`](../../../Complexity/Computability/Ram/Compiler/Language/Arena/ReadFacts.lean)
can combine the matching contents and `small` to obtain `v < a.size`.
With the size equality and width this also controls the increment and
scaled addresses. Merely retaining `v < 2^w` could help the 12 later
occurrences of the same plain bound, but alone cannot justify either
derived expression. An opt-in hook would be useful for invariants whose
consequences cannot already be exposed this way, provided it proves the
stronger fact in the right context. Investigate the kernel rejection
separately before relying on the two-stage fallback.

## Inputs

Use the [R31 archive](R31-history.md#frozen-input) in the existing
`r27-history` scratch. Keep the declaration through `:= by`, add the import
`Complexity.Language.Tactic.Observations` and use the following proof bodies.
All start by unfolding the local `entry` and applying the generated
`SAM.extend_loop1.view_symm_apply` equation to the inverse view. The six
coordinates remain `q, p, xs, last, f, b` on the same heap `h`.

The old `r31a/Direct.lean` matched the archived block byte for byte.
Overlay `rsync -a "$HOME/complexity-loop-night/driver36a/.lake/" .lake/`
once at the scratch root. For each trial use lines 1–2 of the archive,
the extra import, lines 3–14, the corresponding block below, lines 17–18
and `#print axioms Complexity.Language.Examples.SuffixAutomaton.bodyReady`.
The headers compared equal after removing the new import, including
`maxRecDepth 8192` and `maxHeartbeats 4000000`. Run separately from
the scratch root with `trial` set to the section name. Timing excludes
the queue. No tracing options were enabled.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "r39/$trial"
flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -f "elapsed=%e user=%U sys=%S rss=%M exit=%x" \
  timeout 120s lean -j2 -o Direct.olean Direct.lean > trial.log 2>&1
```

### Early

```lean
  simp only [entry, view_symm_apply]
  intro t ctrl e ok
  with_observations [seen, seen.contents.size_eq] =>
    arena_path +reduceBindings
```

### Late

```lean
  simp only [entry, view_symm_apply]
  intro t ctrl e ok
  have room := seen.room
  have size := seen.contents.size_eq
  arena_path +reduceBindings
  run_tac do Lean.logInfo m!"after path: {(← Lean.Elab.Tactic.getUnsolvedGoals).length}"
  all_goals
    have obs := seen.contents
    have small := seen.small
    try read_bound
  run_tac do Lean.logInfo m!"after read_bound: {(← Lean.Elab.Tactic.getUnsolvedGoals).length}"
  all_goals
    have loaded : ∀ {k v : Nat}, h.read xs k = .ok v → v < a.size := by
      intro k v r
      obtain ⟨hi, rfl⟩ := obs.getElem_of_read r
      exact small k hi
    grind only [→ loaded]
```

### Final

```lean
  simp only [entry, view_symm_apply]
  intro t ctrl e ok
  have room := seen.room
  have size := seen.contents.size_eq
  arena_path +reduceBindings
  all_goals run_tac do Lean.logInfo m!"path leaf: {← Lean.Elab.Tactic.getMainTarget}"
  all_goals
    have obs := seen.contents
    have small := seen.small
    try read_bound
  all_goals run_tac do Lean.logInfo m!"late leaf: {← Lean.Elab.Tactic.getMainTarget}"
  all_goals
    have loaded : ∀ {k v : Nat}, h.read xs k = .ok v → v < a.size := by
      intro k v r
      obtain ⟨hi, rfl⟩ := obs.getElem_of_read r
      exact small k hi
    grind
```

### Single

```lean
  simp only [entry, view_symm_apply]
  intro t ctrl e ok
  have room := seen.room
  have size := seen.contents.size_eq
  arena_path +reduceBindings
  run_tac do Lean.logInfo m!"after path: {(← Lean.Elab.Tactic.getUnsolvedGoals).length}"
  all_goals
    have obs := seen.contents
    have small := seen.small
    have loaded : ∀ {k v : Nat}, h.read xs k = .ok v → v < a.size := by
      intro k v r
      obtain ⟨hi, rfl⟩ := obs.getElem_of_read r
      exact small k hi
    grind
```

## Independent replay of Early

[SuffixAutomatonPath.lean](../../../Examples/Language/SuffixAutomatonPath.lean)
declares `Complexity.Language.Examples.SuffixAutomaton.PathReplay.bodyReady`.
The module imports the original `Checks` interface and the two focused tactic
modules. It has no helper declarations. The three imports, `open` command,
options and entire theorem from `theorem bodyReady` through the last tactic
matched the saved Early input byte for byte. The original proof modules
and all four trial logs remain unchanged.

From the Windows library directory, copy only the new source to the same
pinned WSL scratch. Compile the module first and audit the imported theorem
in a separate Lean process. Both commands take the same lock independently.

```sh
set -eu
dst="$HOME/complexity-loop-night/agents/r27-history"
m=Examples/Language/SuffixAutomatonPath
rsync -aR "$m.lean" "$dst/"
cd "$dst"
old=r39/Early/Direct.lean
for section in "/^import /p" "/^open /p" "/^set_option /p" \
    "/^theorem bodyReady/,/^    arena_path +reduceBindings/p"
do
  cmp <(sed -n "$section" "$old") <(sed -n "$section" "$m.lean")
done
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean/Examples/Language
flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -f "elapsed=%e user=%U sys=%S rss=%M exit=%x" \
  timeout 120s lean -j2 -o ".lake/build/lib/lean/$m.olean" "$m.lean"
printf "%s\n" "import Examples.Language.SuffixAutomatonPath" \
  "#print axioms Complexity.Language.Examples.SuffixAutomaton.PathReplay.bodyReady" |
  flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -f "elapsed=%e user=%U sys=%S rss=%M exit=%x" \
    timeout 120s lean -j2 --stdin
```

The module passed in 44.14 s and the separate audit passed in 4.08 s.
The audit reported exactly `propext`, `Classical.choice` and `Quot.sound`.
The diagnostic runs only on stdin. No aggregate import was added.
