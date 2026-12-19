# R25 SegmentBeats machine interface

Namespace Complexity.Language.Examples.SegmentBeats. Four pairwise disjoint
Buffer Nat views mx, snd, cnt, sm, each length 2*n, root index 1, children
2*p and 2*p+1. Complete balanced tree n=2^height, intervals [lo,hi).
Positive keys and positive cap, strict second maximum with zero sentinel.
Store sum of positive keys. A stale child represents its values before the
implicit parent cap. No explicit lazy array.

Beats.chmin mx snd cnt sm p lo hi ql qr cap returns the updated subtree sum.
Count one visit per invocation including pruning and disjoint calls.
Return unchanged on hi ≤ ql or qr ≤ lo or mx[p] ≤ cap.
On full cover and snd[p] < cap reduce sm[p] by (mx[p]-cap)*cnt[p]
and set mx[p] to cap. Otherwise push mx[p] to both children unconditionally,
recurse on both children, pull all four aggregates. Height bounds recursive
edges. The separate Rep.visit proof supplies the tree-level invariant
and admissibility of each pushed cap.

## Bridge handoff

See Machine/Trace.lean in Complexity.Language.Examples.SegmentBeats.
Visit t B ql qr cap p lo hi h s f visits depth uses strict data bound B
(e.g. 2*n + K*n + 1 for a historical key bound K). Depth counts recursive edges, zero for a
terminal visit. Lower.mk records both writes including when top ≤ cap,
matching Stats.push in R25-beats-bridge.md. Pull.mk uses runnerUp and
multiplicity equivalent to Stats.merge. Visit.split threads the two push
heaps, the two child heaps and final pull. The external call needs fitting
arguments, buffer lengths and B ≤ 2^w.

## Observations during the first implementation

* Program.lean, Beats.lower. A push writes unconditionally. Natural
  subtraction makes the reduction zero on a smaller child. Both the
  mx and sm stores still run. Machine/Trace.lower_unchanged is a value
  identity. Neither source nor measured semantics rewrites the heap to
  the old one. The separated view bridge justifies observations.
* Machine/Trace.Lower and Pull carry heap read equations, exact
  intermediate writes and arithmetic bounds. Visit.split connects these
  at the parent, two stale children, two recursive results and final pull.
  The same witnesses supply Machine/Source.Visit.eval and the recursive
  measurements. No instruction count or termination fuel occurs in them.
  The bound B describes data only, including stale data.
* Machine/Source.Lower.eval and Machine/Helpers.lowerPrice each expose
  x - (x - cap) = min x cap to use the first store. Pull.eval and
  pullPrice both select a winner, rewrite runner-up max as addition and
  truncated subtraction, and propagate the equal-key count. Choosing the
  winner and maintaining a strict runner-up are algorithmic. Repeating
  the same branch split and reconciling stored expressions is mechanical.
* Machine/Helpers.storeThen is a local adapter from measured write and
  sequence to a returning continuation. It charges writeCodeSize and
  both dispatch instructions. No library extensions. A partial
  `refine ArenaReturns.read ... ?_` left the tail bound unsynthesized.
  Applying the partially specialized term instead failed on ValueFits
  before resolving the buffer atom. Applying the rule with the loaded
  value, then supplying the read and descriptor and cell ranges separately,
  checked. These repeated obligations are visible in lowerPrice and
  pullPrice. The compiler supplies all prices, including both writes of
  an ineffective cap.
* Machine/Source.exactCall repackages one concrete evaluator equation as
  FunctionTotal. The four wrappers repeat generated tuple construction
  to identify the callee. Without an exact endpoint equality, a caller
  cannot directly use the next child's witness on the returned heap.
* Machine/Layer.layer uses symbolic child prices. The first attempt to
  obtain index safety only after exposing the recursive calls failed
  because the index additions precede those calls. The decision equations
  also need normalization in the intermediate range goals.

## Public API for integration

Execution.lean defines `Visit.measured run fit two width fp flo fhi fql fqr fc`
at depth d+1 for d recursive edges. `Visit.execute run width launch` returns
a FunctionArenaExecution with (value = s ∧ heap = f) ∧ cursor unchanged ∧
steps ≤ price n. `Visit.executeAt run (depth : d ≤ height) width launch`
uses fixed nesting height+1 and additionally returns the bound on every
actual memory address. `price_affine n` splits the per-call charge into
toll*n + price 0. `storage limit height` equals limit plus height+2 ABI
frames. This includes the four preloaded views in limit. The caller
retains actual finalPlacement and nextEntry for the next online request.
No charge is silently assigned to external loading or initialization.

## First-pass measurement

The 25/25/20/15/10/5 planning split covers heap, fact reuse, calls,
control flow, asymptotic and width arguments, and diagnostics. This
author concentrated on fact reuse and compiler costs because the
separate representation author owns row framing and the mathematical
author owns the amortized visit bound. No stopwatch allocation inferred.

* Machine/Layer.layer uses arena_invoke on all seven static call sites.
  Arguments for the two recursive calls needed explicit reflexivity
  after unfolding middle. Children stores both child traces and their
  measured results, plus a depth inequality per child. Visit.measured
  destructures the traces and repackages these facts. Strictness of
  the second maximum and validity of the implicit cap are supplied
  upstream and never reproved in the price induction.
* The false guard equations needed decide_eq_false_iff_not before
  the range proofs could use them. The recursive alternative's bound
  on p+p+1 was projected separately for the two primitive additions
  and unpacked again when charging the calls. Visit.measured needs the
  midpoint bound for induction. Layer needs it again when feeding the
  generated child argument tuples. The recurring need is retaining
  branch-local range facts between those obligations.
* Execution.Visit.executeAt obtains descriptor and argument ranges
  from launch.arguments, widens nesting once and uses the execution's
  physical address theorem. No allocation occurs. The stack includes
  the root and one helper slot. Extra preloaded storage is counted as
  overhead in storage_linear. A compact layout and the initial tree
  construction are caller responsibilities. This module proves one
  update and its maintained sum, without a standalone sum query or
  an online batch driver. Visit.price_le accounts for each entry and
  halt when a caller sums the costs.
* A namespace scan in Examples/Language found only the owned modules
  declaring Complexity.Language.Examples.SegmentBeats. Mathematical
  and representation declarations use Complexity.Examples.SegmentBeats.
  This baseline was implemented with AI assistance.

LOC counts include headers, blank lines, imports, declarations and comments.
Proof LOC counts each block starting with the line containing `:= by`
or the subtype proof opener, through its last tactic line. Private adapters
are included. The trace and Children predicate declarations also represent
author labor outside those proof blocks.

| File | LOC | Proof LOC |
| --- | ---: | ---: |
| Program | 102 | 0 |
| Machine/Trace | 87 | 2 |
| Machine/Source | 101 | 53 |
| Machine/Helpers | 163 | 114 |
| Machine/Layer | 98 | 51 |
| Execution | 122 | 52 |
| Machine/Checks | 34 | 12 |

## Validation

Used the private r25-flag WSL dependency cache with the shared second
lock and direct lean -j2, one module at a time. No build or dependency
changes. The first negative check used Fault where Heap.read needs
Heap.Error. This was a type error, so the preliminary diagnostics for
that declaration were discarded. An unrestricted Nat.add_mul rewrite
in storage_linear selected the stack factor, leaving the right side
opaque to omega. The final rewrite selects the four-array term.

All seven modules passed direct checks. Final axiom probes before
diagnostic removal reported the following exact sets.

* Visit.eval, chmin_total, Visit.measured, Visit.executeAt, Visit.execute,
  price_affine, Visit.price_le and storage_linear each used
  [propext, Classical.choice, Quot.sound].
* no_visit_on_fault and no_lower_on_overflow each used [propext, Quot.sound].
  The former excludes a faulting maximum read even on a disjoint range.
  The latter rejects a multiplication exceeding the stated strict bound.
  Both proofs remain in Machine/Checks.lean.

Only license comments and probe removal followed these checks. Aggregate
integration belongs to the coordinator.

## Additional initialization and nonvacuity check

**Design.** Keep initialization outside the measured code. A total function
labels each node by the summary of its exact input interval. The input
function is arbitrary outside [0, 2^h). Keys requires only positivity and
the upper bound K inside the domain. Height zero, repeated values, and
empty request lists need no special input assumptions.

* Initial/Layout.lean (89 lines, 47 tactic-block lines). Initial.fill
  overlays the left subtree, the right subtree and the parent on old
  labels. The private outside lemma and siblings keep the left labels
  intact. Initial.clean_of_fill propagates (p+1)*2^h ≤ n down the heap
  indices. This repeats the child endpoint calculation in Bridge.Rep.visit.
  Clean is stronger than a general lazy representation. Both children
  use the original keys at every node, so Clean.rep uses Rep.clean without
  assuming any stale witness. The two child Keys proofs reuse split_cells.
* Initial/Buffers.lean (101 lines, 29 tactic-block lines). Initial.data
  materializes the four arrays with Array.ofFn, including index zero.
  Input.represented supplies all four Contents proofs at the same heap.
  Initial.separate checks all six distinct-object inequalities for the
  registered tuple, whose objects are appended from the tail. The row
  proof uses the private readColumn adapter four times to turn equal
  array lengths into legal indices and values. Initial.cursor expands
  the registered cursor sum once. Initial.arena uses ReservedBases and
  ArenaRep.at_cursor to reserve exactly 8*2^h + 1 words including the
  first reserved word. The input placement and state are concrete.
* Initial.lean (99 lines, 27 tactic-block lines). Initial.prepared supplies
  four real objects, their view lengths, separation, clean rows, Rep and
  an arena at every input-admissible width. Initial.sufficient combines
  the standard preloaded width with the bit length required for code,
  stack, products and incoming request fields. Initial.run at that width
  or larger constructs the actual chain with the same replies, final Rep,
  potential and logarithmic bounds as Rep.sequence. The proof extracts
  the four descriptor lengths again to establish EnvFits for every root
  call. Initial.footprint counts the preloaded arrays and h+2 ABI frames.
  Calls.cons covers every touched address. Loading, label computation and
  host scheduling have no claimed RAM price.
* The tactic counts include the opening proof line and omit direct term
  proofs. No public library changes. Recurrent mechanical work includes
  projecting pairwise separation and lengths from the same input tuple
  and relating its cursor to the exact stack base. The tree labeling,
  sibling exclusion and choice of arithmetic bounds remain algorithm work.
  A reusable improvement would retain extents and pairwise separation for
  all array fields alongside the existing registered input observation.

**Checks.** Synced missing verified SegmentBeats dependencies from
r25-beatsjoin into r25-flag. Direct Lean checks under the shared lock
passed for Layout, Buffers and Initial. Axiom probes on Initial.clean,
represented, prepared, cursor, arena, footprint and run each reported
[propext, Classical.choice, Quot.sound]. Removed the probe directives.
All three final files passed a second sequential check without diagnostics.
