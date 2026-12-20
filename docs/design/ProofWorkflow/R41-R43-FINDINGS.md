# What changed for a full splay access sequence?

The short answer at `7146672` is **about ten percent less application
proof text**. A checked compact implementation of the previous approach
requires 1,381 lines of reached proof bodies. The application with paired
work/depth proofs and shared launch evidence requires 1,241. The remaining
1,241 lines are a much larger cost than the final application of
`splay_tree t qs ordered` suggests.

## Fixed target

All versions start from an ordinary strictly ordered binary search tree
and a list of queries. They use the same program, numbering and heap
layout, width threshold, capacities, query answers, source and physical
execution requirements, amortized instruction bounds and distinct-address
bound. There is no insertion or deletion. Initializing the representation
and driving successive calls are host operations outside the stated
instruction bound. Empty trees and empty lists remain admissible.

## Controlled comparison

| Implementation of the same theorem | Reached proof-body lines |
| --- | ---: |
| Archived independent resource inductions with the earlier history argument | 1,399 |
| Independent inductions shortened by hand, same history argument | 1,381 |
| Paired induction, same history argument | 1,282 |
| Paired induction, history carries the launch evidence | 1,241 |

The first two are alternative baselines. Use the shorter one when
reporting changes. Pairing removes 99 lines, and retaining the execution
evidence removes another 41. That makes 140 lines, or 10.1% of 1,381.
The 41 lines alone compare against a version which already uses the
paired induction. The R43 argument-range tactic had no effect on this
client. None of the earlier library rounds are assigned a saving simply
because they were developed before this measurement.

These are replays on one pinned library. No complete historical proof
from before the framework existed is available. The comparison says
nothing about a shortest possible proof, elapsed author time or other
algorithms. For the declarations and checked controls see the
[reconstruction](R44-contrast.md) and [independent audit](R44-accounting.md).

## Where the remaining work sits

| Reached application area | Proof-body lines |
| --- | ---: |
| Search, rotations and functional correctness | 570 |
| Potential, trace and amortization | 206 |
| Instruction and internal call bounds, including launch prerequisites | 213 |
| Input numbering, storage and decoded answers | 154 |
| Linking the execution and space results | 98 |
| Total | 1,241 |

Start at `Complexity.Language.Examples.Splay.Complete.splay_tree` and
traverse constants referenced by types and bodies. Count the union of
source ranges, within the application, of reached theorem and lemma
bodies after the proof delimiter. Count nonblank, noncomment lines,
including term proofs and private auxiliary results. The 96 reached
named proofs include 89 lines in private proofs. Definitions, theorem
statements and generated projections are outside this metric. With
statements, definitions and the source program, reached declarations
occupy 1,952 nonblank, noncomment source lines. Generic library work
is separate. Compatibility exports and unreached alternate proofs
can still cost compilation time.

## One re-elaboration measurement

On the local WSL installation a serial recheck of the 23 application
modules imported by `Examples.Language.Splay.Complete.Result` took
365.16 seconds. Each was checked in a fresh process using `lean -j2`
with fresh application outputs first on the search path and cached
library dependencies. This includes per-process import overhead.
`Cost` and `Depth` accounted for 77.95 and 66.73 seconds, respectively.
They contain both needed shared declarations and older, separate
inductions. The paired module alone took 105.37 seconds. Compiling the
last module alone took 4.22 seconds. These one-run timings do not
establish a speedup or isolate the time spent in the unused proofs.
