# R42 splay client

## Reuse and scope

R41 supplied the tree representation, source totality, paired work and depth,
actual call history, amortization and address set. Its series discarded the
invocation at the launch depth. The final space proof reconstructed it for
an arbitrary history. Within the 25/25/20/15/10/5 reference, this change
focuses on preserving evidence across mutable calls and sharing it between
time and physical space.

`run_with_space` keeps the arguments of `run` and returns
`⟨history, uniform, telescoping, space⟩`. The transition uses
`execute_le_within_of_rangePreserving` with `splay_total` and both projections
of `splay_workDepth_at`. It widens the selected outcome's evidence with
`within.mono_depth depthBound capacity`. The predicate of `AdvancesWith`
keeps this evidence at half the initial node count. After
`exists_history_with`, `chain.heapAccesses_card_le kept` applies directly
because the two unions use definitionally identical arguments, start states
and elapsed steps. The physical bound adds no second realization to the
client. It covers distinct touches including stack reuse, excluding host
setup. Source totality remains independent of time.

## Author work

Counts below are physical proof-body lines after the theorem's `:= by`
through its final tactic, including continuations. They count the three
assigned sources only, including private helpers and compatibility proofs.

| Proof | R41 | R42 |
| --- | ---: | ---: |
| Series construction and estimates | 67 | 69 |
| Projection to the original run type | 0 | 4 |
| Private measured_below | 10 | 0 |
| Arbitrary-history accesses_below | 26 | 26 |
| Arbitrary-history accesses_card_le | 6 | 6 |
| returnedKey_eq_query | 7 | 7 |
| splay_tree | 23 | 22 |
| Total | 139 | 134 |

The public main path drops from 139 to 98 of these lines. The remaining
36 lines support compatibility. Counting all source lines including
statements, comments and blanks gives 339 before and 346 after. Removing
the 23-line private declaration saves compiler lookup, measured runner and
duration plumbing. Repeating the old public statement for its projection
offsets that saving in file length.

The series still supplies the tree invariant, size comparison, argument
ranges, representation, separation and postcondition, and repackages the
generic chain into the archived history. An independently supplied history
has no retained depth witness. Its compatibility proof still recovers the
current input and size, builds a typed launch, supplies the pair and source
precondition, and matches the recorded steps by `outcome.run_halted`.
It discards the instruction estimate from the range-preserving launch.
The cardinality proof still uses injectivity of word decoding. No private
adapter remains.

## Validation and exact reuse check

The first Result check saw R41's public Execution import and failed to
resolve `accesses` and `run_with_space`. After the coordinator's scoped
builds, all three assigned modules passed locked WSL `lean -j2` checks with
the main pinned path first. The five existing public theorem statements
match R41. A scratch import of the public Result module checked
`#print axioms` on `splay_tree`, `run_with_space`, `run`, `accesses_below`
and `accesses_card_le`. Each reported only `propext`, `Classical.choice`
and `Quot.sound`.

The scratch audit recursively counted constant occurrences in the imported
proof expressions, visiting both children of applications and all binder,
let, projection and metadata subexpressions. These are direct syntactic
counts before unfolding, separate from the deduplicated dependency closure.

| Proof body | Referenced constant | Count |
| --- | --- | ---: |
| splay_tree | run_with_space | 1 |
| run_with_space | splay_total | 1 |
| run_with_space | splay_workDepth_at | 1 |
| run_with_space | FunctionLaunch.execute_le_within_of_rangePreserving | 1 |
| run_with_space | FunctionExecution.Within.mono_depth | 1 |
| run_with_space | CallSeries.exists_history_with | 1 |
| run_with_space | CallSeries.History.heapAccesses_card_le | 1 |

The separate `Expr.getUsedConstants` traversal from `splay_tree` reached 108
declarations through types only and 19,450 through types and values including
proofs. It found **zero** dependencies on `Complete.run`,
`Complete.accesses_below`, `Complete.accesses_card_le`,
`FunctionLaunch.execute_le_of_rangePreserving` or `CallSeries.exists_history`.
The archived separate splay cost and depth inductions, `splay_realizable`,
`splay_execute` and both archived sequence theorems are absent. Both
amortized sums and the nil and rotation bounds remain.

The closure reaches `FunctionRealizable.execute_le_within` and
`execute_within`, then uses `Within.heapAccesses_below` and `Within.measured`
for space. The decisive identity is the type of `kept i hi`, evidence about
`chain.call i hi` itself. The union proof consumes that evidence directly.
Thus the added space conclusion requires zero further client launches or
realization recoveries. The count describes one transition proof used for
each request. It does not count runtime requests or imply the compiler's
existing time proof never consults realizability again for its cost witness.
