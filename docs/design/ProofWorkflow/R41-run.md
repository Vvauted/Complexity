# R41 execution

The archive provides source totality, range preservation, argument fitting,
depth capacity monotonicity, invocation overhead, the call history type and
both potential estimates. R38 supplies paired work and depth. This assignment
focuses on proof reuse and call composition within the 25/25/20/15/10/5 plan.

`Complete.run` keeps the archived arguments. At each current tree it passes
the depth and cost projections of `splay_workDepth_at` to
`FunctionLaunch.execute_le_of_rangePreserving` alongside independent
`splay_total`. The returned trace preserves node count and inorder for
the next launch. The proof still assembles the series invariant, launch and
history fields manually because the archived sequence proof keeps its plan
local. Both estimates use one chain of actual halted states and step counts.
Destructure the result as `⟨history, logBound, potentialBound⟩`.

Integration still supplies represented input, word ranges, capacity and
initial memory, specializing queries to `fun i => qs[i]?.getD 0` and count
to `qs.length`. Host preparation and physical access bounds are separate.

WSL required escalation. A repeated directory change broke the first copy,
then over-escaped quotes created an extra Windows copy left for coordinator
cleanup. With a single directory change and ordinary quotes, locked WSL
`lean -j2` compiled `Execution.lean` against the pinned shared imports.
A separate locked stdin check of `#print axioms` reported only `propext`,
`Classical.choice` and `Quot.sound`. No shared import was blocked.

## Transitive audit of Complete.run

In WSL run `bash ~/complexity-loop-night/agents/r41-run/audit.sh` or pass
the compiled module and fully qualified theorem as two arguments. The script
uses the pinned environment, shared build lock and scratch-only Lean input
`Audit.lean.in`. Beside it, `<theorem>.tsv` records one shortest parent path
per declaration and `<theorem>.splay.tsv` expands the Splay paths. The initial
probe needed constructor matching for theorem detection and a CoreM lift.
The control needed the Execution import to expose both sets of declarations.

Starting at the theorem, `Expr.getUsedConstants` recursively visited 79
declarations following only types and 18,662 following types and available
values (`value? (allowOpaque := true)`, including theorem proofs). Both
counts include the root. Traversal crossed namespace boundaries before
filtering. The 189 Splay declarations include generated helpers.
`Lean.findDeclarationRanges?` gave ranges for 131. Their inclusive line
unions by module total 1,659, including doc comments and Execution 22–113.
The 58 missing ranges receive no extra lines. This measures source coverage
of dependencies, not new proof effort.

* Sequence 42–86 contributes the `SplayRunHistory` type, its constructor
  and projections `trees`, `steps`, `initial_tree`, `trace`, `instruction_bound`.
  The type occurs in the statement. The proof constructs the history itself.
* Direct proof edges include `splay_total` (Correctness 106–118),
  `splay_workDepth_at` (SplayWorkDepth 51–215), `sum_steps_le_log`
  (Amortized 85–96) and `sum_steps_add_potential_le` (42–72). The latter
  reaches `SplayTrace.rotations_add_potential_le` and `SplayTrace.access`.
* The pair uses `splay_nil_costBound` and `splay_nil_depthBound` directly,
  and both `rotateLeft` and `rotateRight` cost and depth bounds through
  `leftPair` and `rightPair`. Archived base proofs remain. Cost contributes
  49 covered lines and Depth 34, including `splayDepthBound_le_numNodes`.
* Under `Ram.LanguageCompiler`, `FunctionLaunch.execute_le_of_rangePreserving`
  reaches `FunctionLaunch.execute_le`. The proof uses `CallSeries.exists_history`
  and `CallSeries.History.run`, which reaches `FunctionExecution.run_halted`.
* Neither recursive induction (`splay_costBound_at`, `splay_depthBound_at`),
  `splay_realizable`, `splay_execute`, `splay_sequence_runUntil` nor
  `splay_sequence_runUntil_log` occurs in the full closure. As a positive
  control in the same environment, the archived log theorem reached
  `splay_sequence_runUntil` then `splay_execute` then both old inductions,
  and did not reach `splay_workDepth_at`.

## Public Result audit of Complete.splay_tree

The locked WSL check imported `Examples.Language.Splay.Complete.Result`
from the pinned main path. The separate `#print axioms` check returned only
`propext`, `Classical.choice` and `Quot.sound`. To repeat the traversal use

```bash
bash ~/complexity-loop-night/agents/r41-run/audit.sh \
  Examples.Language.Splay.Complete.Result \
  Complexity.Language.Examples.Splay.Complete.splay_tree
```

The type-only closure has 108 declarations. The full closure has 19,434,
including the root. The statement mentions `SplayRunHistory`. Its constructor
is reached through the proof of `Complete.run`, as are `splay_total`,
`splay_workDepth_at`, both potential sums, `CallSeries.exists_history`
and `FunctionLaunch.execute_le_of_rangePreserving`. The paired proof still
uses the archived nil and rotation bounds. The full result reaches none of
`splay_costBound_at`, `splay_depthBound_at`, `splay_realizable`, `splay_execute`,
`splay_sequence_runUntil` or `splay_sequence_runUntil_log`. Sequence contributes
the capacity definition and the history record with its constructor and projections.

The 23 Splay modules below use names relative to `Examples.Language`.
Of 268 declarations, 186 have source ranges. Missing counts declarations
without ranges. Inclusive line unions count overlaps once per module and
include documentation inside ranges. The six Complete modules contribute
518 lines, SplayWorkDepth 189 and the remaining modules 1,450.

| Module | Reached | Missing | Lines | Inclusive ranges |
| --- | ---: | ---: | ---: | --- |
| Splay.Amortized | 4 | 0 | 65 | 29–40, 42–72, 74–83, 85–96 |
| Splay.Compiled | 12 | 5 | 50 | 31–35, 37–45, 47–55, 57–59, 84–88, 90–95, 97–109 |
| Splay.Complete.Execution | 1 | 0 | 92 | 22–113 |
| Splay.Complete.Numbering | 6 | 2 | 51 | 21–26, 28–36, 38–48, 50–74 |
| Splay.Complete.Result | 4 | 1 | 86 | 25–31, 33–48, 50–112 |
| Splay.Complete.Semantics | 14 | 2 | 104 | 25–55, 57–59, 61–62, 64–67, 69–78, 80–93, 95–134 |
| Splay.Complete.Space | 5 | 1 | 69 | 23–45, 53–60, 70–98, 100–108 |
| Splay.Complete.Storage | 21 | 9 | 116 | 22–26, 28, 30–31, 33–35, 37–41, 43–62, 64, 66–71, 73–75, 77–80, 82–89, 91–148 |
| Splay.Correctness | 10 | 7 | 88 | 29–87, 89–104, 106–118 |
| Splay.CorrectnessBasic | 8 | 0 | 101 | 28–37, 44–52, 54–58, 60–70, 72–82, 84–94, 96–117, 119–140 |
| Splay.CorrectnessLeft | 2 | 0 | 185 | 25–116, 118–210 |
| Splay.CorrectnessRight | 2 | 0 | 198 | 26–126, 128–224 |
| Splay.Cost | 8 | 1 | 49 | 29–31, 33–39, 41–47, 49–53, 55–61, 63–69, 71–83 |
| Splay.Depth | 6 | 1 | 34 | 27–29, 31–36, 38–42, 44–56, 188–194 |
| Splay.Potential | 23 | 5 | 131 | 26–27, 29–32, 34–35, 37–40, 42–44, 46–50, 52–55, 57–60, 62–69, 76–80, 82–93, 95–98, 100–109, 111–120, 122–135, 137–150, 152–164, 166–178 |
| Splay.Program | 29 | 11 | 90 | 25–114 |
| Splay.Rotation | 3 | 0 | 31 | 25–38, 40–45, 47–57 |
| Splay.RotationTree | 2 | 0 | 74 | 27–63, 65–101 |
| Splay.Search | 24 | 10 | 126 | 24–37, 39–53, 58–61, 63–66, 68–71, 73–78, 80–85, 90–92, 94–96, 98–100, 102–107, 109–114, 216–225, 227–268 |
| Splay.Sequence | 19 | 0 | 51 | 35–40, 42–86 |
| Splay.Specification | 13 | 0 | 26 | 27–32, 38–41, 55–63, 65–71 |
| Splay.Trace | 20 | 0 | 151 | 27–51, 57–67, 69–72, 74–76, 78–81, 83–87, 100–101, 103–109, 111–117, 119–128, 130–196, 198–203 |
| SplayWorkDepth | 32 | 27 | 189 | 21–24, 26–29, 32–39, 41–48, 51–215 |
| **Total** | **268** | **82** | **2,157** | |
