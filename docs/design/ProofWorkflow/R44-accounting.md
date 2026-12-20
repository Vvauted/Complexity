# R44. Independent accounting for the ordinary tree theorem

## Frozen baseline

All five preliminary estimates agree with the independent count at
`7146672`. The unit is a distinct (file, physical line) inside a reached
declaration. The root is
`Complexity.Language.Examples.Splay.Complete.splay_tree`, including its
statement and proof. The result measures source size for this particular
theorem. It cannot tell how many lines a frame tactic could remove.

| Reached source commands | Commands | All lines | Lines with code | Proof body lines |
| --- | ---: | ---: | ---: | ---: |
| Theorems with outer `by` | 89 | 1,727 | 1,638 | 1,234 |
| Theorems with direct terms | 7 | 29 | 24 | 7 |
| Definitions, abbreviation, structures and inductive type | 30 | 253 | 202 | — |
| `source_program Implementation` | 1 | 90 | 88 | — |
| Total | 127 | 2,099 | 1,952 | 1,241 |

The 147 removed lines comprise 145 comment-only lines and two blank
lines. The 96 theorem commands occupy 1,662 code lines. A line containing
both the end of a statement and the beginning of a term counts once in
the declaration and once in the body subset. Local reasoning inside a
proof counts with that proof. Inline evidence inside a definition stays
in its definition. Imports, namespace setup, section variables and outer
options lie beyond the declaration ranges.

## Reachability and overlap

I checked the Windows diff against `7146672` for
`Examples/Language/Splay/` and `Examples/Language/SplayWorkDepth.lean`.
Both were clean. In WSL I imported the public
`Examples.Language.Splay.Complete.Result` and Lean. Starting with the
root, I followed `getUsedConstants` in each constant's type and available
value, visiting each name once. I selected by defining module using
`getModuleIdxFor?`, so private declarations and the separate
`SplayWorkDepth` module survive. All 23 imported application modules
contributed. I stopped at library boundaries, including 315 distinct
direct references into `Complexity` modules (130 theorem constants).

* Of 263 reached application constants, 182 had a range from
  `findDeclarationRanges?`. They yielded 164 distinct ranges. Eighteen
  constants share `Program.lean` lines 25–114, including three generated
  equations and `splay_total_iff`. The trace recursor shares the inductive
  range. Another 37 ranges sit inside larger declarations, including
  fields and constructors. Taking the union avoids all those duplicates.
* The 81 without ranges comprise 64 `_proof` auxiliaries, nine `_simp`
  auxiliaries, four equations and four matchers. Removing the last name
  component of each gave a reached constant with a range. I traversed
  their dependencies and assigned no additional source lines. The name
  check identifies plausible parents, without reconstructing source
  positions for generated terms.
* The 134 named theorem commands in those modules include 38 outside
  the term closure (504 body lines by syntax). These include the separate
  `splay_costBound_at` and `splay_depthBound_at` inductions (155 and 121),
  both one-line projections from the paired proof, and other independent
  results such as `splay_sequence_runUntil`. Importing compatibility
  proofs still incurs build work. `Complete.Execution.run_with_space`
  takes `pair.depth` and `pair.cost` directly from `splay_workDepth_at`.
  The reached rotation and empty-tree bounds in Cost and Depth still
  contribute 13 and 14 body lines respectively.

## Independent boundary checks

I first masked line and nested block comments, retained line breaks,
and counted nonempty source after the outer `:= by` or direct `:=`.
Separately I parsed all 23 source files with Lean's `parseHeader` and
`parseCommand`. For each theorem I selected the right-hand syntax,
descending past the outer `by` only for a tactic proof. I collected
line numbers from nonempty atom and identifier tokens and compared
the sets per theorem. All 96 matched. The same token check on whole
commands, excluding documentation comments and outer options, agreed
with the source scan for all 127 commands.

All 96 syntax tails matched the declaration end line and column.
The end position is exclusive at the character level. The last token
lies on that line in every case here. For example, `Result.lean`
has a range starting at the doc comment on line 49 and ending at
110:37. Its 22 body lines run from 89 through the final
`exact returnedKey_eq_query a i hi` on 110. Dropping the end line would
lose the terminal tactic and erase single-line proofs.

| Correctness theorem | Body lines inclusive | Count | Last tactic |
| --- | --- | ---: | --- |
| `CorrectnessLeft.lean` · `zig_zig_left` | 36–116 | 81 | `exact .zigZigLeft recTrace` |
| `CorrectnessLeft.lean` · `zig_zag_left` | 129–210 | 82 | `exact .zigZagLeft recTrace` |
| `CorrectnessRight.lean` · `zig_zig_right` | 37–126 | 90 | `exact .zigZigRight recTrace` |
| `CorrectnessRight.lean` · `zig_zag_right` | 139–224 | 86 | `exact .zigZagRight recTrace` |

Together these four bodies occupy **339 lines**. Similarly named
potential lemmas are separate. The seven direct terms are
`rotateRight_depthBound`, `rotateLeft_depthBound`, `of_trace`,
`numNodes_eq`, `rank_eq_of_numLeaves_eq`, `rightPair` and `leftPair`.
The terms in `Specification.lean` line 41 and `Trace.lean` line 101
start on the statement line.

## Adaptation and remaining work

No application adapter or library change was made. The count includes
20 existing private theorem bodies totaling 89 lines. They contribute
9 in Amortized, 8 in Numbering, 20 in Semantics, 26 in Storage, 4 in
Search, 11 in Trace and 11 in SplayWorkDepth. The last group includes
both rotation pairs, `layerRoom` and `recursiveRoom`, in addition to
the 160 public body lines of `splay_workDepth_at`. The public source
transport through `splay_correct` and `splay_total` costs another seven
and five lines already included in the total.

This audit removes no proof obligations. The four branches also
establish recursive results, tree representation, separation, rotations
and trace facts. A later comparison must isolate actual frame transport,
include new private helpers and retain the real intermediate heaps and
containment evidence. The size estimate excludes elaborator and tactic
implementations, failed attempts and the cost of developing imported
infrastructure. Formatting and dependency choices can change it.

## Validation and failed probes

I saved the probes, failed attempts and reports under the isolated WSL
directory `~/complexity-loop-night/agents/r44-accounting`. Each Lean run
used the shared pinned `lake env printenv LEAN_PATH`, `LEAN_NUM_THREADS=1`
and exclusive `flock "$HOME/.complexity-loop-second.lock" lean -j2` on
one scratch file. No rebuild or shared source edit was performed.

* The first two dependency probes failed on loop syntax and unavailable
  `ConstantInfo.isTheorem`. A `repeat` loop and matching `.thmInfo`
  worked. `Tree.lean` produced `tree.txt`. Its
  `#print axioms Complexity.Language.Examples.Splay.Complete.splay_tree`
  reported only `propext`, `Classical.choice` and `Quot.sound`.
* The first text scan found 95 proofs and 1,240 lines. It missed
  `@[simp] theorem rank_nil` in `Potential.lean` lines 34–35.
  Including the attribute recovered its single tactic.
* The first parser pass stopped at the scoped triple in
  `splay_correct`. Opening `Std.Do` and `Part.TotalCorrectness` as in
  the file fixed parsing. `Bodies.lean` and `Source.lean` succeeded.
  Three command starts required accounting for enclosing
  `set_option … in` lines at Compiled 30 and SplayWorkDepth 31 and 50.
  The final scratch comparison in `summary.txt` had no unmatched
  commands, body line differences or end-position differences.
