# Roadmap

Write one high-level program, state its correctness with ordinary Lean/mathlib
values, and prove its complexity with ordinary mathematics. Shared compiler
proofs connect both claims to the same implementation. RAM is the backend, not
the algorithm author's proof language.

The [language design](HIGH_LEVEL_LANGUAGE.md) states the semantic boundaries;
the [module guide](STRUCTURE.md) explains the implementation's dependency layers.
Detailed mechanisms and acceptance obligations live in the linked topic documents
below. These milestones are capabilities, not a serial queue: memory, proof
interfaces and backend support must develop together.

## Active integration gate

**Still open.** New programs should use `source_program P where`.
Its actual source action, heap-indexed mathematical observations and optional
total-function model are distinct. A missing pure model must not reject an
otherwise supported effectful program.

The [complete integration checklist](design/Integration.md) records both checked
work and every remaining obligation. The outstanding work is:

- Share resolved operations and control-flow lowering completely; retain
  `(native)` naming compatibility and the older `(pure)` preparer without
  presenting them as separate recommended languages.
- Complete remaining nested-loop combinations, especially mixtures of local
  and function completion. Normal and function-returning finite ranges support
  self-calls whose descent follows from fixed captures or the actual range bound;
  this does not cover every loop/recursion combination.
- Generate mathematical-local guard/body interfaces from field representations;
  authors supply invariants, descent and genuine effect/range facts, not private
  slots, raw-environment transport or `Part` plumbing. Normal array-preserving
  rounds now have generated named mathematical locals and correspondence, used
  by the array-record while consumer. Completion-aware rounds reuse the same
  field representations through supplied effect contracts. The scoped loop's
  guard/body source proofs now use native mathematical-local observations;
  loop correctness and arena composition reuse those same contracts without
  manual visible-tuple or entry transport. Direct native proof entries currently
  require complete identity-represented locals; general heap-backed observations
  retain their relational contracts. Mathematical loop composition now also
  accepts effectful guards: their actual final model and heap feed the body,
  while continuing rounds decrease relative to the pre-guard state. The
  preserving-guard interface is a specialization of this general rule.
  Next extend the direct proof workflow to non-identity field representations,
  automate supplied effect/frame contracts across construct combinations,
  and simplify remaining fragment
  readiness proofs without hiding an equally long private adapter.
  Do not assign a pure transition to arbitrary mutation or mistake a retained
  buffer handle for unchanged contents.
  For non-identity fields, retain actual local witnesses and their heap-indexed
  relations: a mathematical array does not determine its handle or aliases.
  [Heap framing](ComplexityDocs/Verification/FrameAutomation.lean) transports
  buffer observations through supplied effects, including writes and fresh
  allocations. [Heap changes](ComplexityDocs/Verification/HeapChange.lean)
  compose represented results when a conserved observation determines
  the permitted cells. The caller still supplies the representation
  after mutation and the observation law. A changed child root requires
  an actual store in the tree specialization. Extracting effects across
  general block completions and transporting arbitrary representation
  predicates remain open.
  On a fixed heap, use [realization safety](ComplexityDocs/Verification/RealizationSafety.lean)
  to discharge an individual access or word-range obligation after
  structural realization. Selected read equations can arrive after the
  structural pass. Matching the view and index still requires the right
  heap. Progress, width for the updated value and a changed heap's frame
  remain explicit when the context cannot supply them.
- Compose function equations and state contracts through the same heap-indexed
  representation, including actual aliases and intermediate heaps.
- Migrate the remaining existing consumers, retaining their original mathematical
  statements and same-program RAM bounds, and check the library, Examples and
  manual together on 0v0.

**Induction on a successful call.** If `success` states that the source
action returned a value and a heap, use
[`induction success using P.f.induct_eval`](ComplexityDocs/Verification/SourceInduction.lean).
The cases follow the checked body. Recursive hypotheses start on the
heaps actually passed to the children. [Range updates](../Examples/Language/SegmentBeats/Induction.lean)
use this to protect a sibling between two calls. [Splay](../Examples/Language/Splay/Induction.lean)
composes the recursive frame with the intervening writes and rotations.
The [interval maximum](../Examples/Language/PeakInduction.lean) uses
separate semantic and resource motives, then joins them at one launch.

Use `P.f.induct_cert` for [call evidence](../Complexity/Language/Verification/CallEvidence.lean)
at each reached child. Its `post` projection requires the domain of the
chosen contract at this actual entry. Its `total` projection is a contract
for the exact entry. The same two operations are available on the source
observation of a [halted call](../Complexity/Computability/Ram/Compiler/Language/Arena/Measured/Certified.lean).

When a mathematical derivation already tracks more than the program
exposes, `certified_fold%` specializes its recursor to prove two predicates
together. The source steps have access only to the source predicate at
the children. The second proof can use both. This works with
[direct recursive fields of indexed propositions](../Complexity/Language/Verification/CertifiedFold.lean)
and [unary induction principles](../Complexity/Language/Verification/CertifiedBranch.lean).
The author still chooses how mathematical indices describe the program.
Proof-dependent child fields and nested recursion need a different rule.

The author still proves existence of the first success on legal inputs,
representation facts and numerical bounds. A loop supplies its actual
exit and call hypotheses at reachable iterations. With
[`Exec.loop_invariant`](../Complexity/Language/Verification/LoopInduction.lean),
one preservation proof carries an invariant to the last guard in
[both exit modes](../Examples/Language/IterationInduction.lean).
Progress is a separate obligation. Direct self calls receive hypotheses.
Other callees supply successful equations to which contracts can be
applied. Simultaneous motives across mutually recursive functions and
automatic discovery of mathematical descent relations remain open.

**Reusing mathematical control flow.** Prefer Lean's generated `.induct_unfolding`
when it exposes the cases and result used by the program. For a
different descent pattern, [branch induction](ComplexityDocs/Verification/BranchInduction.lean)
packages the chosen splits and verified recursive hypotheses in one
elimination principle. Instantiate it separately for source evaluation
and for resources. Select a motive which admits any fresh arguments and
heaps needed by the caller. A shared guard does not transport reads
through a write or imply a price.

**Sharing work and internal call depth.** The
[paired statement and function bounds](ComplexityDocs/Verification/WorkDepth.lean)
let an author choose branches, unpack a representation and take recursive
hypotheses once. The existing two structural passes still calculate their
own bounds. The optional `ram_source_bounds` step uses compiler-derived
call charges and field widths, then tries linear arithmetic with the
author's simplifications. Use `ram_bound` on a single comparison.
Unresolved resource comparisons and call premises remain visible.
Use `ram_source_bounds +local using [helpers]` to include local paired
induction hypotheses. At a call with competing bounds on the same
function, the tactic checks the arguments and heap against their domains.
It asks for an explicit choice if more than one applies. The
[tree descent](../Examples/Language/SplayWorkDepth.lean) uses one list
of fixed helpers across all nonempty branches.

In the [range update](../Examples/Language/SegmentBeats/Machine/VisitBudget.lean)
two calls have the same index but different child proofs, arguments
and heaps. The split combines the selector, both pushes, both visits
and the join. `ram_bound` matches a projected price to a definitionally
equal operand of another charge at the same callee. The
[bisection](../Examples/Language/PeakBudget.lean) instead uses two
different child sizes and an explicit recurrence for each of work and
depth. Neither conditional proof supplies launch readiness.

If the same body already has a measured return, keep its recursive
argument in one place. In the two examples above
[`ArenaReturns.workDepth`](ComplexityDocs/Verification/WorkDepth.lean)
projects the conditional work and depth at the same entry. Source
determinism aligns the reached states. A realization at another width
retains its own word evidence. The witness used for this projection
cannot supply a physical launch or select a uniform width policy.
Use [`ram_from_measurement using rule`](ComplexityDocs/Verification/FromMeasurement.lean)
for a determined statement or exact function entry. It can find
a proof-local width for scalar fields and values indexed by a
finite natural interval. Supply any model absent from the goal.
It does not infer an unbounded family, change a fixed width or
discharge an arbitrary relation between the model and memory.

After proving totality and a paired bound, use
[`FunctionWorkDepth.execute_covered_within`](ComplexityDocs/Verification/PairedLaunch.lean)
at a represented launch. Supply the two input proofs on the same
arguments and heap. They may have different domains. A restricted
range cover can suffice even if another function in the same table
can overflow. The [tree access sequence](../Examples/Language/Splay/Sequence.lean)
uses a whole-table cover and one common stack allowance. The returned
value, final heap, instruction bound and stack evidence belong to
one outcome. This boundary assumes a preloaded invocation.

Use `budget.named work depth` when a client names both inferred
charges. The names must agree with the certificate. To expose a
fixed allowance once before induction, use
`ram_cost_eq layer := coefficient [helperMaximum]`. This equation
expands the static sizes of visible statements. Recursive progress,
call preconditions and the comparison with the proposed coefficient
remain proof obligations.
For a loop with uniformly bounded guard and body depth, use
[`function_depth%`](ComplexityDocs/Verification/FunctionDepth.lean).
A continuing round and a direct return both reuse the same capacity.
For state-dependent loop bounds the interactive depth step still stops
at the loop by default. Use `ram_source_depth_step +loops` to request
the uniform rule. For [consecutive calls](ComplexityDocs/Verification/CallInputs.lean),
one option is to give the contracts in execution order. A later precondition may need an
observation from an earlier postcondition at its actual returned heap.
For a straight-line chain on a specified domain, use
`function_budget% program fn on pre using [(resources, total), …]`
to infer both prices. Calls can be separated by primitive bindings,
known tests, reads, assignments and stores. Supply one pair for each
reached call. Alternatively, use `+local` with a collection of contracts.
A [recursive descent](../Examples/Language/PeakBudget.lean) can use
two child contracts for the same function, one for each half.
The [alternating traversal](../Examples/Language/AlternatingBudget.lean)
uses the same helper three times. At the last call it needs a proof
about the updated contents of the first buffer. The solver checks
applicability at each entry and asks for a choice when different
contracts apply. For a [parameterized helper](ComplexityDocs/Verification/CallFamilies.lean)
list the theorem itself. The input can determine a model from an actual
read or an array observation. An exact argument tuple can also determine
multiple parameters, as in the
[recursive range cut](../Examples/Language/SegmentBeats/Machine/CutBudget.lean).
If a parameter occurs only in a bound or return condition, supply it
explicitly. Each operation uses the current heap. The
[store example](ComplexityDocs/Verification/IntermediateCalls.lean)
uses the first return to select a cell, updates it and calls a reader
there. An [alternative proof](ComplexityDocs/Verification/CurrentCalls.lean)
starts with the original contents and index range. It obtains the
intermediate heaps from the first helper and the next write. In the
[two traversals](../Examples/Language/TraversalSteps.lean), a branch
selects a cell to clear between two calls. Its proof needs the frame
of the first call and actual separation, even at two different
view names. The WP and paired prefix share the operation prover.
The work includes dispatch, the reached local instructions and
both calls. Sequential helper frames share capacity.

A bound may depend on the mathematical inputs of
the enclosing declaration. [Two recursive scans](../Examples/Language/DependentCalls.lean)
use the first postcondition to choose the second prefix. In the
[table-driven case](../Examples/Language/SelectedCalls.lean), a
successful lookup at the returned index supplies both the bound and
value of the intervening read. The [range update](../Examples/Language/SegmentBeats/Machine/CutBudget.lean)
selects its next call from a returned tag. A fresh result
without a proved relation to the model cannot set an outer price.
The result applies to successful realizations. Establish
termination and realizability separately, and account for other storage
when deriving a space bound. A [measured continuation](ComplexityDocs/Verification/MeasuredGuards.lean)
can retain source guard facts across calls. For a list of preloaded
operations use [series](ComplexityDocs/Verification/ArenaSeries.lean)
with [admission](ComplexityDocs/Verification/BatchAdmission.lean).
A bound on additional reservations proves admission only. Deriving
per-operation evidence from arbitrary representations remains open.

**Checked local-return boundary:** nested scratch and `while` value blocks now
use visible completion contracts. `Scope.make` exercises a reachable local
return from its loop; the source contract and actual RAM workspace theorem have
been checked together. The shared rule requires invariant preservation and
decrease only for continuing rounds. Cleanup still sees the full state, and all
added control instructions belong to the changed compiled program. This does
not finish general mathematical-local automation or range integration.
Normal finite ranges with fully modeled bodies inside local `do` value blocks
retain their fold model, including allocating iterations. Fully modeled
`if`/`Option` rounds, including nested mixed return/continue branches, instead
have an `Option payload × state` summary and Lean `forIn` model for local completion.
Correspondence retains the actual result, locals and heap of the same source
loop: only continuing rounds advance, and a completed round leaves through the
real stopped guard. The active pending slot may change; ancestor slots and fixed
captures remain preserved. The local payload need not have the enclosing
function's result type. This adds neither a second source loop nor runtime
allocation for the mathematical summary. Fully modeled function-level finite-range
returns also have checked mathematical correspondence through actual return
control, without local-completion slots. Automatic action correspondence and
refinement are also checked for two nested finite ranges with an inner function
return. Normal and function-returning finite ranges also have checked self-recursion
with descent from fixed captures or the actual range bound. Broader nested-loop
combinations, mixed local/function completion and full models of arbitrary heap
mutation remain open; no new RAM bound follows from the model.
The scoped while's resource proof reuses the visible guard/body contracts through
a shared completion-aware readiness rule, without a second termination proof or
manual `Part`/private-slot reconstruction. The same ranges, scratch capacity and
physical workspace bound remain explicit. A named-loop entry selects the checked
completion coordinates and frames. Its mathematical entry now reuses the same
guard/body model contracts, rather than restating their state/effect relations;
word ranges, fragment readiness and capacity remain explicit.
Named fragment entries normalize guard/body coordinates and compose an actual
standalone call with its scalar continuation. The scoped consumer no longer
assembles argument environments or splits call/sequence executions by hand;
it supplies the worker's existing certificate and ordinary range facts.
General allocating continuations still use the underlying readiness rule.
The source proof uses `model_completion_contract` to compose its mathematical
guard/body contracts with the invariant, progress and result facts. Their native
proof entries map the original actions through a proved identity-coordinate
equivalence, retaining actual control, completion payloads and heaps. Older
visible-local contracts are compatibility consequences, not separate proofs.
Local-state representations survive without a pure body model; the raw buffer
field observes only the handle, with contents still proved by the worker contract.
The final stopped guard also has a shared realization rule, retaining the saved
result's range condition rather than a private payload-slot proof.
Nested scratch proofs consume their existing visible body contracts directly;
the remaining callbacks establish non-escape and the postcondition after
trimming the actual final heap. This retains intervening writes, not an entry
heap snapshot. General effectful-guard contract composition is proved at source
and RAM-readiness levels; the current scoped consumer exercises its preserving
specialization, not automatic inference of a mutating guard's contract.

## M0 — Decisions and questions to settle

Retain one user-written implementation, independent typed semantics, budget-free
correctness and termination, actual sharing/effects, and backend-derived costs.
Reuse Lean, Std and mathlib without changing dependency pins or adding CSLib.
The [abstraction boundary](HIGH_LEVEL_LANGUAGE.md#the-abstraction-boundary)
assigns mathematical obligations to authors and routine lowering to the library.

## M1 — Function definitions and proofs that feel like Lean

Generated ordinary functions and checked total-source correspondence work for
supported scalar/structured and represented fragments. One native termination
argument feeds correspondence; `Part.get` of the desired answer is not the
implementation. `P.f_contract_iff_triple pre post` exposes the existing
`FunctionTotal` contract as standard strict triples over ordinary parameters
and an initial heap, with the actual result/final heap in the postcondition.
It fixes total correctness and excludes faults, without adding a WP, pure model
or budget. The source proof can enter `mvcgen` after rewriting `P.f_eq`, using
its existing loop specification instead of an intermediate evaluation contract.
Algorithmic invariants, descent, exit facts and the actual returned-value
observation remain author obligations.
Fully modeled mixed return/continue `if`/`Option` branches,
including nested branches, compose inside local value blocks and their finite
ranges. A completion summary retains the selected payload and state; following
statements inside the block run only on continuation. Supported typed `do`,
`if` and Option/List `match` value bindings share the state-carrying proof boundary, retaining
final outer mutable bindings across their existing joins. Their correspondence
is heap-indexed, not an unchanged-heap exact equation. The selected branch and
original return-marker placement are preserved; this does not complete general
nested-loop or effectful-control integration.
Mutual-recursion proof ergonomics, broader combinations and
equation normalization remain work. See the
[function-proof milestone](design/Verification.md#function-proof-milestone).

## M2 — Mutable algorithms with mathematical data contracts

Traversal, disjoint slices and imported/multiple calls reuse mathematical contents
and actual frames. Traversal and copy compose their counted loops through one
shared rule for descent and transitive frames, retaining their existing array
invariants and update/exit proofs. Shared loop rules and tactics remove part of
the lexical and execution transport. General mathematical-local interfaces, potential/allocation
setup and routine witness packaging remain open. See the
[mutable-contract milestone](design/Verification.md#mutable-contract-milestone).

## M3 — A language that can express structured algorithms

Supported records, products/options, shared Lists, arrays, calls, loops and
self-recursion must compose through the common entry. The
[data/operation coverage](design/Containers.md#language-and-data-coverage),
[frontend](design/Frontend.md) and [container composition](design/ContainerFrontend.md)
documents retain the exact scope. General element layouts, dependent/refined
runtime types, general patterns, closures, remaining numeric operations,
`break/continue`, I/O and persistent array encapsulation are not complete.
A mathematical container view alone does not implement its runtime operations.

## M4 — Allocation, lifetime and encapsulated local mutation

Monotone initialized allocation and scoped scratch reclamation have checked
source semantics, compiler connections and consumers. Rootedness, backward links,
aliasing and finite capacity remain explicit. General lifetimes and persistent
pure results are open; physical workspace is not exact peak-live space.
See the [memory milestone](design/Memory.md#allocation-and-lifetime-milestone)
and [scoped reclamation checklist](RECLAMATION_TODO.md).

## M5 — Source-level complexity and complete published claims

Same-execution instruction bounds, structural budget composition and fixed-type
`Program.Correct`/`Program.TimeO` interfaces are checked, including uniform
linear time for native record append. `Program.SpaceBound` and `SpaceO` add
same-execution physical-word bounds, with parsed-input, ArrayFunction and
persistent-session interfaces. Source arena bounds transfer through separate
heap and stack regions without charging the unused address gap. Exact
reachable-live space, further operation adapters and general loop/recursive
resource automation remain open. See the
[space guide](ComplexityDocs/Verification/Space.lean), [resource analysis](design/Resources.md) and
[container resource composition](design/ContainerResources.md).

`Program.ExpectedTimeSpaceOOn` and its pointwise-target variant add average
time under a specified input PMF, with samplewise physical space for the same
compiled executions. Parsed interfaces and deterministic-to-expected bridges
reuse existing correctness and resource proofs; the pointwise variant requires
a finite right-hand expectation. Correctness still covers every legal input.
See [expected resources](ComplexityDocs/Verification/ExpectedResources.lean).
Internal random sampling and a randomized compiler bridge remain open.

Reusable natural-input preparation now retains an explicit protocol cache.
It uses actual buffer writes and geometric allocation, with source correspondence
and a physical heap/stack region bound on the same RAM invocations. Stateful
prepared session contracts preserve this cache across callbacks. Old input views
may be overwritten; candidate-owned objects are not reclaimed. The geometric
bound controls loader reservations, not arbitrary candidate workspace or native
RSS. See [reusable inputs](ComplexityDocs/Verification/ReusableInputs.lean).
Automatic lifetimes for arbitrary linked or returned objects remain open.

## Evidence and backend maintenance

The [consumer evidence](design/Consumers.md) distinguishes source correctness,
complete RAM results and remaining limitations. Its splay section records the
checked access/sequence proof and retained initial potential; top-tree mathematics
does not supply a dynamic logarithmic implementation.

[Backend and connection-layer work](design/Backend.md) remains first-class:
compiler maintainers need reusable register, frame, call/return and measured
simulation interfaces even when algorithm authors do not see them.
Behavioral equivalence alone transfers neither termination backward nor exact
instruction counts.

## Next work and when to change direction

Scoped reclamation and its same-source physical workspace guarantee are checked;
see [RECLAMATION_TODO.md](RECLAMATION_TODO.md). General lifetime inference and
encapsulation are not consequences of those theorems. The first bottom-up allocation queue is complete; see
[FOUNDATIONS_TODO.md](FOUNDATIONS_TODO.md) for its scope and checked builds.
The checked foundations include allocation, linking, source/resource contracts,
array-task statements, top-tree mathematics, native finite ranges and inferred
uniform budgets. Their successful consumers establish the stated supported
fragments, not missing container, lifetime or dynamic-algorithm interfaces.

The complete splay path already uses shared mathematical input/output contracts,
named cost selection and a typed runner result. The source proof can
[replay a single equation](ComplexityDocs/Verification/SourceReplay.lean)
from successful reads, stores, helper results and branch comparisons.
The author still supplies those equations at their actual heaps.
For a `TotalWP` goal use [`source_path`](ComplexityDocs/Verification/SourcePath.lean)
to follow statements justified by the selected comparisons and
successful operations. It propagates local assignments and each returned
heap. An early return skips the rest of the sequence. If the path stops,
supply the missing observation or split on a mathematical comparison
and resume. Use `set_option trace.Complexity.sourcePath true in`
to locate the blocked step.

For a helper, pass its source contract with `source_path calls [first, second]`
in the order of the calls. An unresolved input remains a proof obligation
at the corresponding entry. The [table-selected scans](../Examples/Language/SelectedCalls.lean)
use `via` to transport the same two contracts through the actual embedding
in the totality proof and in the budget. Only the budget needs a resource
theorem for each helper.

If the results are already known, list the successful evaluations in
`source_path +local calls [second, first]`. This option checks each call
at the actual arguments and heap. The same equations can supply the source
part of `ram_source_calls +local using [second, price, first]`.
The [linked update](ComplexityDocs/Verification/PointwiseCalls.lean)
uses three named evaluations. The callee's table is known before
transport through `via`. The equations identify return values and final
heaps. Facts about which other views survive the update still need a
frame proof. For an ordered contract slot write
`FunctionTotal.of_eval_at first`.

For a theorem with input parameters, the same two tactics can
[infer them at each call](ComplexityDocs/Verification/CallFamilies.lean).
A returned read and a singleton frame can expose a conditional value
when the next view may alias the first. If a later traversal has
a price that depends only on a preserved size, give the proved identity
to the cost pass. For example, `ram_source_calls +local using […] simp [Array.size_map]` normalizes the [price of each continuation](ComplexityDocs/Verification/CallPrices.lean)
while its local witnesses are still in scope. The input predicates and
the source postconditions still refer to the actual updated contents.
When a price really depends on the return, the caller needs a uniform
bound or a more precise contract.

When stating a complete function price, `ram_source_bounds_intro` and
`ram_source_calls_intro` accept an [algebraic formula](ComplexityDocs/Verification/WorkDepth.lean)
such as a fixed stopping cost plus a product. If the work expression
already exposes the two initialization instructions, the exact constructor
can infer the body's allowance. Otherwise the paired step can include
initialization in the final comparison. To keep a reducible large
constant intact during introduction, apply `FunctionWorkDepth.of_entry`
explicitly and introduce the arguments, heap and input. The [charged
caller](ComplexityDocs/Verification/CurrentCalls.lean) illustrates a
comparison with an existing budget plus symbolic slack.

For several reads from one table, try `source_path +reads` with a
`Buffer.Contents` fact or `source_path +reads using [seen.read]` with
an indexed theorem. A known equation takes precedence. The operation
supplies its own address. The rule must establish the range and any
other premises there.

For a write, `heap_write h.write xs i v as next written updated`
constructs the actual successor heap, equation and writer contents.
The [rotation](../Examples/Language/Splay/Rotation.lean) uses the
first successor as the second input and proves the frame at the end.
For a WP proof use `source_path +access` to infer the operands from
the reached statement. This mode includes indexed reads and prefers
a known write. It needs current contents and a justified index to
construct a new one. A changed cell can be visible through
[another view](ComplexityDocs/Verification/Store.lean). In that case
the new observation uses `Buffer.afterStore`. Keeping the old contents
requires evidence that the cell was unaffected. See the
[move after a call](ComplexityDocs/Verification/PathEffects.lean) for
an update at a returned heap and a final read through the next write.

The [suffix automaton](../Examples/Language/SuffixAutomaton/Machine/Round.lean)
still needs the table transition and rank decrease. Machine ranges
and the bounds on a round are checked separately.
The [selection pass](ComplexityDocs/Verification/SelectedEvidence.lean)
can expose nested facts from a known representation with caller-chosen
rules. The resource proof uses this for root and child observations
without opening the argument of a recursive call. At a launch,
[`ram_call_input using [entry]`](ComplexityDocs/Verification/SelectedInputs.lean)
can discharge a missing input from a nested proof field of the supplied
record. The field must hold at the requested arguments and heap. The
solver leaves mathematical rewrites to the author. The tree descent, representation
and logarithmic potential arguments remain genuine mathematical work. The next
improvement should make another author reuse these interfaces without learning
environment encodings or repeating source facts in a second resource proof.

1. Extend the checked allocating-call proof pass from its current ordinary
   constructor, fold and typed-join consumers. Uniform wrapper budgets follow
   from `StmtArenaCostBound` and explicit or [registered operation certificates](ComplexityDocs/Verification/RegisteredCalls.lean).
   For `Program`
   entries, `program_wrapper_cost` can determine a size-indexed budget before
   introducing the input, word width and heap limit; it follows the actual
   generated body without consumer-written packing or import-index formulas.
   The append consumer checks both this inferred budget and its complete
   `program_time_asymptotics` composition, with the public `TimeO` statement
   unchanged. The latter uses [growth comparisons](ComplexityDocs/Verification/Growth.lean)
   to compose products and sums. Constant absorption needs `1 =O(growth)`,
   derived automatically for common polynomial targets at infinity.
   [Expanding a run](../Examples/Language/ExpandRun.lean) reuses one measured
   body to prove both pointwise affine and fixed-width budgets. The caller
   still justifies the input domain, capacity and termination.
   The two straight-line constructor wrappers retain their exact counts.
   `ArenaMeasured.execute_le_of_bound` publishes a retained `steps + 2 ≤ bound`
   through `execute_eq`, preserving the same typed outcome; this bound already
   includes initialization. `execute_le` uses that route for a separately supplied
   cost certificate. Independent mathematical specifications remain separate;
   `execute_eq` retains exact counts in the constructor-pair and selected-branch
   consumers. Known returned values no longer need existential witness packaging
   in the structural pass. Indexed calls compose supplied mathematical-input
   bounds. `StmtArenaCostBound.while_model` reuses source guard/body `BlockSpec`
   contracts at actual intermediate heaps. The fold cost proof consumes its
   public mathematical round contracts, keeping the same program, signature and
   `remainingCost + 17` bound without repeated execution transport.
   `while_range_rel` reuses the range's `guardRel`/`bodyRel` for normal rounds and
   direct function returns; its body budget covers the whole actual iteration.
   Direct returns pay the existing `+17` control charge without a later guard.
   Saved local completion instead uses `while_range_completion_rel`, retaining
   its actual final false guard and the `10 + 11` control overhead. The uniform
   `while_range_rel_linear` and `while_range_completion_rel_linear` combine
   supplied guard/body bounds with `Std.Legacy.Range.size` and the existing
   `whileLinearBound`; no handwritten linear potential is needed.
   These remain loop cost bounds, not complete
   function RAM or readiness guarantees. Eligible nonrecursive range sites
   expose `stateRel`, `entry_rel` and `guard_rel`/`body_rel` (or preserving variants),
   reused from the same correspondence proofs. The generated `Site.pending`
   names the actual slot in the running premise.
   `ram_source_range_arena_cost` selects the published contract from the actual
   loop `Code` and supplied `stateRel`, without switching preserving variants.
   It composes normal, direct-return and saved-local-completion ranges with
   independent uniform guard/body bounds; explicit `using` needs `running` only
   for saved completion.
   Captured source observations remain supplied facts, not decoded handles.
   The structural arena-cost pass preserves the named loop goal. The range
   tactic's `entry` form reuses the ordinary checked relation and observations to
   infer the start, model and captures. The unchanged `prependRange` now has an
   inferred enclosing-function cost certificate and an affine-in-count body
   envelope, including initialization once.
   Preserving entries still use explicit `using`; readiness,
   capacity and actual RAM execution remain separate obligations.
   Nonuniform per-round costs already compose through `while_model`: the
   unchanged array-record `repeatAppend` reuses generated mathematical round
   contracts and the actual append cost as its array grows. Its inferred function
   envelope has a finite-sum identity and an all-input polynomial bound, using
   existing APIs without new tactics or metadata. `ArenaReady.while_model_of_measured`
   delegates to `while_model_of_exec`, handling view coordinates and `at_exec`
   witnesses for supplied round measurements. Their resource postconditions may
   use source observations at the actual final heap; heap and cursor may change.
   The guard still preserves its mathematical model, and the body completes normally.
   `ArenaMeasured.of_totalWP` combines existing source totality with resources
   for that same execution; `at_exec` aligns the measurement with a given execution.
   The array-record loop has exact cursor growth equal to its cumulative
   reservation, with word/element ranges and capacity explicit and aliases allowed.
   Its measured-round callbacks prove resource preservation with `mono_post`;
   reserve recurrence, invariant preservation and zero remaining reserve at exit
   remain mathematical obligations, not new time or peak-live-space bounds.
   The function resource/measured interfaces connect this to an actual halted
   invocation with the original `copies` contract and nonuniform cost bound,
   retaining the real launch and capacity premises. Old arrays are not reclaimed;
   this is not peak-live space or an input-loading bound. The existing structural
   arena pass now composes this consumer's surrounding bindings, sequence and
   return, without handwritten environments or execution cases. `RepresentationFits`
   composes supplied embedding, array, product and view certificates; this consumer
   applies its mathematical record certificate to actual entry, round and return
   observations instead of repeating descriptor/field range projections.
   `ram_source_arena_step using total as currentTotal` now transports existing
   totality through primitive bindings and sequences, retaining a matching proof
   at the next other statement; this consumer obtains loop totality automatically.
   A sequence retains continuation totality at the actual intermediate state only
   on normal completion; early return neither executes nor charges the suffix.
   `ram_source_arena_walk` also covers decisions, option matches, access,
   allocation and scratch scopes. Measured calls can carry totality across
   an actual returned heap. Further layouts, general allocating-loop setup
   and automatic source-space inference remain open. Algorithmic/element
   ranges, scalar-update equations and capacity remain supplied. Recursive or
   shared-continuation proofs without published contracts remain outside the
   named range entry.
   `push` and `reverseAppend` use inferred wrapper costs, preserving their
   published bounds.
   Source postconditions now also flow into later input-dependent call budgets;
   the allocating `reverseSum` path uses this to traverse its actual new List.
   Direct measured-call composition now removes execution-witness unpacking in
   the reverse/append and allocation-then-traversal resource proofs. Continue
   composing supplied loop contracts: the fold now lifts its existing finite
   source loop through the shared indexed readiness rule, with time bounds
   applied separately to that same execution. `List.Fold.execute_le` publishes
   its bounded `arenaMeasured` with independent source `program_total`, without
   repeating callback relocation or packaging `cost.execute` witnesses. Its
   statement, ranges, capacity, reservations and costs are unchanged.
   Remove remaining resource-result bookkeeping without assuming arbitrary
   potentials, budget comparisons or
   guard/body admissibility can be inferred. The fixed-heap
   `StmtCostBound` cannot silently stand in for a bound on allocating execution;
   retain the existing arena cost relation and function contracts. The `prependPair`
   and `reverseAppend` migrations include their leaf wrappers: removing argument environments from
   the outer theorem alone is not enough. The allocating fold now reuses its
   ordinary-parameter measured entry without constructing a resource index.
   Extend that operation interface where actual consumers still assemble one,
   and compose the structural pass with existing loop/recursion contracts. Arbitrary resource
   indices cannot be guessed from raw handles; frontend metadata may expose the
   correspondence, not assert operation prices. Reuse the loop-specific coordinate
   pass and named-loop setup while removing remaining resource-result packaging
   in existing consumers, retaining the supplied leaf contracts, ranges, capacity
   and mathematical bounds. The traversal now selects its view/frames and reuses
   `TotalWP.of_blockSpec` through shared tactics, with no private adapter.
   Its proof leaves still contain mathematical mutable-coordinate patterns;
   general potential and allocating-loop setup are separate follow-up work.
   The two length-indexed List fold cost certificates now use
   `FunctionArenaCostBound.mono` to strengthen their mathematical preconditions
   and compare budgets, without unpacking executions. The shared rule reuses
   the same execution, readiness and compiler cost; it does not infer a budget,
   word range or capacity.
   Three allocating-List leaf cost proofs also reuse
   `FunctionArenaCostBound.of_stmt` for the function wrapper, without unpacking
   execution witnesses or restating its overhead.
   Reuse source totality and actual heaps without another per-program termination
   proof. A shorter public theorem must not hide an equally long private
   connection proof.
2. Preserve native finite-range correspondence and inferred uniform budgets.
   The prepared local-completion `forIn` view carries `Option Result × Mutable`,
   erasing the cursor from its state and closing over immutable captures.
   `Stmt.forIn_range_step_completion_eq` reuses `forIn_range_hom` twice,
   requiring reconstruction of the full state after every round, including early
   completion. The reduced-state list proof and nested completion consumer have
   been checked on 0v0; source execution and its heap/body trace are unchanged.
   Functions whose trace contains a completion range now receive `Family.f_model_eq`
   for explicit rewriting of their mathematical body. Local reductions move
   `Prod.map` through `Option.elim`/`if` using `Option.elim_comp` and `apply_ite`,
   and reduce `Id` pure/bind and concrete tuples; no global simp rules are added.
   The checked List proof uses this equation and its original mathematical
   induction without per-field callback transport; nested branches are also
   checked. This does not promise a simplest normal form for arbitrary callbacks.
   Fully modeled `if`/`Option` finite-range bodies now also have checked
   function-level return correspondence through the existing return-aware range
   observation rule. The actual `Control.returned`/`whileReturn` path retains its
   payload and heap, without a local value block or pending slot. A returned
   round neither advances the cursor nor adds a false-guard iteration; raw
   lowering is unchanged. Automatic action correspondence and refinement also
   cover a two-level finite-range nest with an inner function return, retaining
   the actual payload, locals and heaps. A private allocating List consumer also proves
   the batch result `(budget, (values.take (batches * budget)).reverse)`.
   The algorithm's mathematical identity remains a separate proof obligation.
   Normal and function-returning finite ranges also compose enclosing self-calls
   whose decrease follows from fixed captures or the actual range bound. Lean's
   well-founded preprocessing exposes `index < stop` to the author's termination
   proof; ordinary model equations remain `foldl`/`forIn`. Generated correspondence
   reuses that argument at the actual intermediate heap; model equations need not
   have a simplest normal form. Broader nested-loop combinations, especially
   mixed local/function completion, remain follow-up work.
   Dependent bounds, recursion descent and algorithmic potentials remain
   mathematical obligations, not guessed annotations; no new RAM bound follows.
3. Extend the represented native frontend from its checked scalar, List and
   recursive product/option result joins. These compose their heap-indexed
   relations across allocation, with real slot initialization and field copies.
   Scalar `headOr`, optional `headOption` and compound `inspectOrPrepend`
   have same-invocation RAM bounds. `ArenaObservation.publish` combines
   their ordinary results with the observed heap, cursor and structural
   price. A mutable consumer observes a borrowed argument after a write
   and retains its cell frame. Extend
   remaining operation and pattern interfaces through these shared cost and
   publication rules, retaining actual callee readiness and capacity. Preserve the
   selected branch's heap, old shared tails and separate compiler-derived cost; do not
   evaluate or charge both branches. List matching already invokes the actual
   Uncons root/read operation before the existing Option match. Preserve that
   path, not a heap-independent inverse or free mathematical decomposition.
   Compose preservation only for proved-stable leaves and their combinations;
   mutable arrays and exact-heap observations are not stable under arbitrary
   shape extension. Extend List operations and their ordinary-parameter resource
   interfaces on this basis, retaining one declaration and its mathematical
   function. Further operations and lifetime machinery should follow concrete
   missing capabilities, not an algorithm catalog. This fragment is not a
   complete persistent collection library.
4. Extend space-proof automation over the physical-word interfaces. Their
   fixed input seed and actual access unions cover intermediate scratch and
   stack accesses, including persistent prepared sessions.
   [Address covers](ComplexityDocs/Verification/Footprint.lean) compose
   execution cuts and intervals once the caller supplies a common cover.
   A [history of calls](ComplexityDocs/Verification/RecordedSpace.lean)
   can retain depth evidence during construction. For an existing history
   with only runner equations, first recover the depth guarantee at the
   recorded entry. `FunctionExecution.Within.below_of_run` transfers the
   address bound at precisely the recorded duration. The scoped consumer
   bounds repeated scratch reuse without multiplying by repetition count.
   Exact reachable-live storage still needs a distinct lifetime observation;
   it is not implied by footprint, final cursor or sufficient capacity. Keep
   input loading, driver, width and word-versus-bit boundaries explicit, and
   infer routine region composition without guessing algorithmic lifetime facts.

Before broadening an interface, review the complete author proof: what
mathematical work remains, what bookkeeping disappeared, and what assumptions
changed? If a short public theorem depends on an equally long private adapter,
revise the interface. If a memory choice prevents a required sharing or returned
value pattern, revisit that choice before expanding its API. If a generic rule
has no consumer beyond its own demonstration, do not expand a theorem catalog.

The [research report](DESIGN_RESEARCH.md) records the cross-prover evidence and
decision boundaries; the [literature notes](LITERATURE.md) connect individual
results to existing mechanisms. Neither transfers another system's cost model
or guarantees to this repository. Further research should answer a concrete
open obligation, not delay the shared interface work indefinitely.

Use existing Lean consumers for implementation checks on 0v0; no local
compilation, checksum machinery or unrelated test framework. Design-only changes
need no Lean build. Keep current capabilities and planned interfaces visibly
separate, and update this roadmap when the evidence changes rather than append
another implementation diary.
