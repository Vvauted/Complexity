# R38 historical replay on splay

## Scope and frozen comparison

The two archived targets are `Splay/Cost.lean:118–276` and
`Splay/Depth.lean:63–186` under `Examples/Language`. I used the full
theorems at the original precondition and prices, including the empty
tree, arbitrary represented nodes, all four recursive grandchildren and
both rotation orders. I recompiled both without edits. The paired proof
is in [SplayWorkDepth.lean](../../../Examples/Language/SplayWorkDepth.lean).
It imports Depth for public definitions, empty-tree and rotation results.
Neither archived recursive theorem occurs in the new proof. No archive,
aggregator or dependency changed.

For the same `Implementation.program`, `Implementation.splayId` and
`splayCostPre key query tree`, `splay_workDepth_at` proves

* work `splayLayerBound * (searchDepth key query tree + 1) + 2`,
* internal depth `splayDepthBound tree`, definitionally `tree.height / 2`.

The two named projections `splay_costBound_of_workDepth` and
`splay_depthBound_of_workDepth` type-check against those exact archived
statements. The outer work initialization is counted once. The four
recursive cases retain `callCost_eq_add` and both rotation charges in the
allowance. Depth composes sequential calls by maximum. These are bounds
conditional on a successful realization. They supply neither termination
nor an allocation bound.

## First run and recovery

The first run was the delivered source with precisely these reversions.
This also specifies the unsuccessful input without duplicating the file.

1. Change the paired theorem limit from 800000 to 400000.
2. Remove the single `have resultWidth` line.
3. Replace each four-line `iterate 2` block with the following two
   lines at the indentation of `iterate`.

```lean
· simp_all only [splayCostPre, Implementation.splay_onArgs,
    Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]
```

The initial diagnostics included these exact excerpts.

```text
Examples/Language/SplayWorkDepth.lean:101:14: error: omega could not prove the goal:
 k := ↑(fieldCount Implementation.signatures[Implementation.splayId].result)
Examples/Language/SplayWorkDepth.lean:119:20: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  callCost ?program ?fn ?bodySteps
in the target expression
  splayCostPre key query x (Env.cons keys (Env.cons left (Env.cons right (Env.cons value✝ (Env.cons query Env.empty)))))
    heap
Examples/Language/SplayWorkDepth.lean:202:18: error: Tactic `simp` failed with a nested error:
(deterministic) timeout at `whnf`, maximum number of heartbeats (400000) has been reached
```

The second recursive premise belonged to the depth traversal. The first
bullet had discharged only work's precondition. The two passes introduce
their own successful read witnesses. The fix uses the same local
simplification twice, each time focused on its own premise. No equality
between independent states was supplied. The other adapter proves the
scalar result width by `rfl` once before branching. The second run passed
all branches without warnings at 800000. The two archived declarations
each use 400000. The first timeout included failing goals, so this does
not establish a minimum limit or a checking speedup. The static allowance
alone uses `maxRecDepth 2048`, as in the archive.

## Checked shorter control and counts

After the paired run I checked a stronger separate-pass control. Cost
reported unused and unreachable tactics at 210 and 267. I removed only
those two `all_goals trivial` lines in the scratch copy. In Depth I removed
the four local descent proofs and applied the same height simplification
and arithmetic as the paired proof directly at their four final goals.
Both shorter scripts passed. The control gives the old proofs the benefit
of writing each of those four final steps on one line. No claims about
global minimality follow.

Line counts include theorem headers through the final proof term, excluding
comments, blank separators, options and module scaffolding. Unchanged public
definitions, rotation and nil lemmas are shared inputs. The new file is 238
physical lines including all scaffolding.

| Count | Archive | Shorter separate control | Paired |
| --- | ---: | ---: | ---: |
| Recursive declarations | 159 + 124 | 157 + 108 | 172 |
| Extra projection lines | 0 | 0 | 5 + 4 |
| Private theorem lines | 19 | 19 | 24 |
| Total counted lines | 302 | 284 | 205 |
| Strong inductions | 2 | 2 | 1 |
| Tree / left / right structural splits | 6 | 6 | 3 |
| Explicit comparison splits | 12 | 12 | 6 |
| Terminal cases including nil | 20 | 20 | 10 |
| Representation node decompositions | 6 | 6 | 3 |
| Key and child read facts extracted | 18 | 18 | 9 |
| Child root read simplifications | 8 | 8 | 4 |
| Strict size proofs and IH uses | 8 each | 8 each | 4 each |
| Nonempty step invocations / underlying traversals | 18 / 18 | 18 / 18 | 9 / 18 |
| Recursive / rotation certificate entries in step lists | 8 / 16 | 8 / 16 | 4 / 8 |
| Recursive precondition scripts / executions | 8 / 8 | 8 / 8 | 4 / 8 |
| Final nonempty work / depth inequalities | 9 / 9 | 9 / 9 | 9 / 9 |
| Explicit search progress / auxiliary depth descent proofs | 4 / 4 | 4 / 0 | 4 / 0 |
| Recursive-declaration `omega` sites | 32 | 28 | 24 |

The four additional grandchild splits inside search progress remain in
all versions. Nil uses one work weakening and the unchanged depth result.
The archive has three private arithmetic lemmas (3 + 4 + 12 lines).
Their visibility requires independently establishing the same allowance
from public code size in this file. The paired version uses two arithmetic
lemmas (8 + 8), two rotation bundles (4 + 4), and the local result-width
fact already counted in the main theorem. The measured reduction against
the shorter control is 79 lines with helpers and projections included.
The remaining duplicated preconditions suggest exposing a shared
successful-read transport before branching into price traversals. A useful
negative control would change one intermediate heap and require separate
evidence whenever the two reads cannot be identified.

## Reproduction and audit

From the standalone library root in WSL, using the assigned private cache
and a single direct process per lock acquisition, the equivalent commands
are

```bash
set -eu
dst="$HOME/complexity-loop-night/agents/r37-blind"
rsync -aR Examples/Language/Splay/{Cost,Depth}.lean Examples/Language/SplayWorkDepth.lean "$dst/"
cd "$dst"
rsync -a "$HOME/complexity-loop-night/driver38a/.lake/" .lake/
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean/Examples/Language/Splay
check_module() {
  flock "$HOME/.complexity-loop-build.lock" lean -j2 -o ".lake/build/lib/lean/$1.olean" "$1.lean"
}
check_module Examples/Language/Splay/Cost
check_module Examples/Language/Splay/Depth
check_module Examples/Language/SplayWorkDepth
flock "$HOME/.complexity-loop-build.lock" lean -j2 --stdin <<'LEAN'
import Examples.Language.SplayWorkDepth
open Complexity.Language.Examples.Splay
#print axioms splay_workDepth_at
#print axioms splay_costBound_of_workDepth
#print axioms splay_depthBound_of_workDepth
LEAN
sed '210d;267d' Examples/Language/Splay/Cost.lean > ShortCost.lean
sed '101,104d;116,119d;150,153d;165,168d;s/· omega/· simp only [splayDepthBound, Tree.height]; omega/' \
  Examples/Language/Splay/Depth.lean > ShortDepth.lean
check_module ShortDepth
check_module ShortCost
```

All five final module checks and the audit exited 0. Each of the three
axiom reports listed exactly `[propext, Classical.choice, Quot.sound]`.
The archive and shorter variants were measured as separate source inputs.
The paired client uses the original imported leaf theorems throughout.

## Revision B — replay on matching read contexts

Everything above records revision A. Its line numbers, file length and
reproduction instructions refer to the restored A client. The final
source for this comparison uses B's single premise step.

### Exact restoration of A

In the final 230-line client, replace the two lines beginning at each of
118, 136, 176 and 194, processing from the bottom upwards. Preserve the
indentation preceding the bullet. The A block at that indentation is

```lean
iterate 2
  focus
    simp_all only [splayCostPre, Implementation.splay_onArgs,
      Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]
```

The following equivalent transformation runs in the private scratch after
copying the final file there. It writes only the scratch module. I checked
the inverse transformation against the saved A input line for line.
The restored blocks start at 118, 138, 180 and 200. To reproduce A's
initial failure, restore A first and then apply the three reversions
under **First run and recovery** above.

```python
from pathlib import Path

path = Path("Examples/Language/SplayWorkDepth.lean")
lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
assert len(lines) == 230
for n in (194, 176, 136, 118):
    i = n - 1
    k = lines[i].index("· simp_all only")
    pad = " " * k
    lines[i:i+2] = [
        pad + "iterate 2\n",
        pad + "  focus\n",
        pad + "    " + lines[i][k+2:],
        "  " + lines[i+1],
    ]
assert len(lines) == 238
path.write_text("".join(lines), encoding="utf-8")
```

### Order and outcome

1. Finished A and retained its source before copying
   `rsync -a "$HOME/complexity-loop-night/driver38b/.lake/" .lake/`
   in the same private cache. Ran `check_module Examples/Language/SplayWorkDepth`
   on the unmodified A source under B. Exit 0, no diagnostics.
2. Replaced just the four blocks with one focused bullet each, retaining
   the exact simplification list. Repeated the direct module check under
   B. Exit 0 on the first attempt, no diagnostics. There was no B failure
   in either run. A second simplification succeeding on the old script
   did not establish that it was closing a second premise. The reduced
   script closes one premise and immediately proves work and depth in
   distinct bullets at each recursive site.
3. After that build, ran the three `#print axioms` commands above in a
   fresh locked `lean -j2 --stdin` process importing the final module.
   Exit 0. Each of `splay_workDepth_at`, `splay_costBound_of_workDepth`
   and `splay_depthBound_of_workDepth` reported exactly
   `[propext, Classical.choice, Quot.sound]`.

| Count | Shorter separate control | A | B |
| --- | ---: | ---: | ---: |
| Recursive declaration lines | 265 | 172 | 164 |
| Private helpers / lines | 3 / 19 | 4 / 24 | 4 / 24 |
| Projection lines | 0 | 9 | 9 |
| Total counted lines | 284 | 205 | 197 |
| Recursive premise scripts / explicit discharges | 8 / 8 | 4 / 8 | 4 / 4 |
| Strong inductions / terminal cases | 2 / 20 | 1 / 10 | 1 / 10 |
| Node decompositions / read facts | 6 / 18 | 3 / 9 | 3 / 9 |
| Structural traversals / nonempty price comparisons | 18 / 18 | 18 / 18 | 18 / 18 |
| Recursive declaration arithmetic calls to `omega` | 28 | 24 | 24 |
| Heartbeat limit per recursive declaration | 400000 | 800000 | 800000 |

B saves 87 counted lines against the shorter control, including all
helpers and projections, and 8 against A. The remaining four obligations
still use the child reads and subtree representation at their own call
sites. The width fact, two rotation bundles, two arithmetic lemmas,
progress proofs, prices and assumptions are unchanged. This client
exercises matching fresh binders within each case. Its four different
grandchild cases stay separate. It does not independently exercise a
mismatched telescope or a deliberately missing hypothesis, so the
successful replay alone cannot establish refusal in those cases.
