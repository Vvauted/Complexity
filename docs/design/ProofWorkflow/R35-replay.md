# R35 historical replay of range-cap admission

## Scope and comparison

This is a post-freeze replay of the integrated R33
[SegmentBeatsSeries](../../../Examples/Language/SegmentBeatsSeries.lean).
The control is the existing application of `run_amortized` with all its
conclusions. Comparing with the earlier archive's `Rep.sequence` would
also change the execution and footprint interfaces. The only question here
is how to supply `Legal` for an arbitrary list of cuts. Positivity and
`EnvFits` depend on the request and fixed parameters even as the tree
model changes. No reservation or growth estimate is needed.

The procedure rebuilds the frozen dependencies and unmodified application
in the private WSL cache. It audits that compiled application, then feeds
Lean the full example through standard input with the admission import,
the private theorem removed and its one use replaced. The replay imports
the archived operation facts through the original imports. It never
imports the baseline application into the replay proof.

## First result and checked replacement

The baseline passed. The first direct `ArenaSeries.Legal.of_mem` substitution
failed at `args u hu` in `And.intro`. Lean inferred a field proof for a
single unknown type where the entire `EnvFits` proof was required.
[`EnvFits`](../../../Complexity/Computability/Ram/Compiler/Language/Layout.lean)
begins with an implicit `∀ {τ}`. The failed `Rep.series` audit included
`sorryAx` from error recovery. This run is rejected.

Keeping the same expression and writing `@args u hu` to prevent implicit
specialization passed. Lean can also infer the initial model, schedule and
predicate. With the Admission import, the complete final argument is

```lean
(.of_mem fun u hu => And.intro (pos u hu) (@args u hu))
```

Giving `P` explicitly and using ordinary pair notation also passed. The
script below records all four forms.

## Author work and checks

All private setup in this example disappears. The induction over requests
lives once in `Legal.of_invariant`, specialized to a trivial invariant by
`Legal.of_mem`. The caller still pairs the two proofs at the same membership
witness. There is no new local induction, helper, invariant or premise.

| Item | Integrated R33 | R35 short form |
| --- | ---: | ---: |
| Private admission lines including statement | 9 | 0 |
| Client list inductions | 1 | 0 |
| Lines added to the existing call | 0 | 1 |
| Focused imports | 3 | 4 |
| Application lines under the [R33 counting convention](R33-replay.md) | 89 | 81 |

The old argument shared a line with the initial state. The new argument
uses one continuation line. Including the extra import saves seven nonblank
client lines overall. This measures a single known client and excludes the
shared library implementation.

All five dependencies, the unmodified application and the three successful
replays passed direct Lean checks. For both the baseline and each accepted
replay, `#print axioms` for `Rep.capCall` and `Rep.series` reported only
`[propext, Classical.choice, Quot.sound]`. The new `Legal.of_mem` reported
`[propext, Quot.sound]`. Both original rejection examples still check
insufficient stack at the specified depth and a non-fitting head request.

All nine premises remain. The author still supplies the initial tree and
arena, separation, index and arithmetic bounds, width, capacity, positive
caps and fitting arguments. The same `Visit.executeAt`, `step_bound`,
cursor invariant and `run_amortized` proof establish the ordered replies,
source evaluation, final representation, peak admitted frames, cumulative
address bounds and both instruction bounds. Admission alone establishes
none of these execution facts. This case does not test model-dependent
headroom or the reservation rule.

## Reproduce

Run in WSL Bash from the Windows working directory with the pre-cached
private scratch. The default is `short`. Set `MODE=first` for the expected
failure, `MODE=fixed` for the one-character fix or `MODE=typed` for the
explicit predicate. Only the baseline writes an application object file.
The variants and audits go through Lean's standard input.

```bash
set -euo pipefail
cd Complexity
dst="$HOME/complexity-loop-night/agents/r33-archive"
a=Complexity/Computability/Ram/Compiler/Language/Arena/Series
deps=("$a" "$a/Amortized" "$a/Space" Complexity/Analysis/Reservation "$a/Admission")
app=Examples/Language/SegmentBeatsSeries
rsync -aR "${deps[@]/%/.lean}" "$app.lean" "$dst/"
cd "$dst"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
lock="$HOME/.complexity-loop-build.lock"
for module in "${deps[@]}" "$app"; do
  echo "$module"
  mkdir -p ".lake/build/lib/lean/${module%/*}"
  flock "$lock" lean -j2 -o ".lake/build/lib/lean/$module.olean" "$module.lean"
done
audit() {
  echo '#print axioms Complexity.Examples.SegmentBeats.Rep.capCall'
  echo '#print axioms Complexity.Examples.SegmentBeats.Rep.series'
}
echo 'R33 baseline audit'
{ echo 'import Examples.Language.SegmentBeatsSeries'; audit; } | flock "$lock" lean -j2 --stdin
echo 'R35 replay'
python3 - "$app.lean" "${MODE:-short}" <<'PY' | flock "$lock" lean -j2 --stdin
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text(encoding='utf-8')
start = source.index('private theorem capsLegal')
stop = source.index('/-- A single root launch', start)
assert len(source[start:stop].strip().splitlines()) == 9
old = ' (capsLegal (x := x) pos args)'
assert source.count(old) == 1 and '#print' not in source
forms = {
    'first': '''(ArenaSeries.Legal.of_mem (m := x) (rs := us) fun u hu =>
        And.intro (pos u hu) (args u hu))''',
    'fixed': '''(ArenaSeries.Legal.of_mem (m := x) (rs := us) fun u hu =>
        And.intro (pos u hu) (@args u hu))''',
    'short': '(.of_mem fun u hu => And.intro (pos u hu) (@args u hu))',
    'typed': '''(.of_mem (P := fun u => 0 < u.cap ∧ EnvFits w (rootArgs t h u))
        fun u hu => ⟨pos u hu, args u hu⟩)''',
}
body = (source[:start] + source[stop:]).replace(old, '\n      ' + forms[sys.argv[2]])
assert 'capsLegal' not in body and 'private theorem' not in body
print('import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Admission')
print(body)
print('#print axioms Ram.LanguageCompiler.ArenaSeries.Legal.of_mem')
print('#print axioms Complexity.Examples.SegmentBeats.Rep.capCall')
print('#print axioms Complexity.Examples.SegmentBeats.Rep.series')
PY
```
