# Complexity

A Lean library for proving what a program computes and how much time and space
its compiled word-RAM execution uses. The source language has its own semantics.
The verified compiler connects proofs about this source to machine execution.

## Start with a two-word input

How much work does it take to turn `#[3, 7]` into `#[7, 7, 7]`? The input
always has two words. The first word determines how much memory the program
initializes, so a constant bound in the number of input words would fail.

```lean
import Complexity.Program.ParsedResources

source_program Expand where
  def run (xs : Array Nat) : Array Nat := do
    let count := xs.getD 0 0
    let value := xs.getD 1 0
    return Array.replicate count value

def expand : Complexity.Program (Array Nat) (Array Nat) := program% Expand.run
```

[Read the complete proof](Examples/Language/ExpandRun.lean) or follow the
[walkthrough](docs/ComplexityDocs/GettingStarted/Resources.lean). The proof
includes zero-length output, both reads, initialization and the initial input
footprint. Correctness holds without a budget. One actual execution meets both
resource bounds at every admitted word width.

With [elan](https://github.com/leanprover/elan) installed, run these commands
from the checkout. The toolchain and mathlib revision are pinned.

```sh
lake exe cache get
lake build Examples.Language.ExpandRun
lake build Complexity Examples ComplexityDocs
```

## Automate the routine goals

The [periodic timer](docs/ComplexityDocs/GettingStarted/PeriodicTimer.lean)
shows how to infer a constant instruction bound and specialize a proof to
a smaller input domain. For other goals, see the
[automation guide](docs/ComplexityDocs/Verification/Automation.lean).

Use `import Complexity.Program.Automation` for the tactics below. The smaller
`Complexity.Program.ParsedResources` suffices for the packet example.
[Reading two cells](docs/ComplexityDocs/Verification/AuthorImport.lean)
starts from just the automation import. It proves both calls legal and
infers their cost and nesting. Array operation certificates still
require the scoped instance declaration shown below.

The two reads have the same implementation. Their return values play different
roles. The first determines the allocation cost and the second supplies the
element. With `open scoped Complexity.Program.ArrayCertificates`, the body
proof in [ExpandRun](Examples/Language/ExpandRun.lean) uses three tactics
after introducing the input and its width proof `h`.

```lean
  program_array_input h [0, 1]
  program_wrapper_measured
  all_goals program_cost_arith
```

The first derives range and capacity facts for the two input fields. The next
selects theorems for calls and carries the observations into later calls.
The last checks the resulting charges. The same body theorem
supports an asymptotic proof and a literal 64-bit budget. For a new primitive,
[register a certificate](docs/ComplexityDocs/Verification/RegisteredCalls.lean).
See [choosing a tactic](docs/ComplexityDocs/Verification/Automation.lean) for
the required imports and how to handle remaining goals.

## Choose a proof path

| Goal | First interface to look at | Checked example or guide |
| --- | --- | --- |
| Prove a mathematical property of one source entry | `program%`, `program_correct` | [Typed programs](Examples/Language/Program.lean) |
| Reuse a raw proof through partial decoders | `CorrectParsed.of_correct`, `program_footprint … using …` | [Payload length](Examples/Language/Payload.lean) |
| Publish an input-indexed function contract | `Correct.of_functionTotalAt` | [Array query](Examples/Language/PeakProgram.lean) · [Other input types](docs/ComplexityDocs/Verification/IndexedTotal.lean) |
| Interpret a fixed input format and bound a run | `CorrectParsed`, `BodyBound`, `program_resources` | [Expanding a run](Examples/Language/ExpandRun.lean) |
| Check literal step and word budgets | `TimeSpaceBoundParsed.of_body` | [Fixed-width proof](Examples/Language/ExpandRun.lean) |
| Reuse operation costs and return values | `program_wrapper_cost`, `program_wrapper_measured` | [Chained calls](Examples/Language/RegisteredCalls.lean) |
| Compare mathematical growth rates | `growth_bound` | [Products and sums](Examples/Language/Growth.lean) |
| Construct a write from a view and an index bound | `heap_write h.write xs i v as next written updated`, `source_path +access` | [Rotation](Examples/Language/Splay/Rotation.lean) · [Disjoint and overlapping views](docs/ComplexityDocs/Verification/Store.lean) |
| Preserve observations across writes | `heap_frame`, `heap_frame_steps` | [Aliasing and slices](Examples/Language/FrameAutomation.lean) |
| Follow a single read through writes and caller frames | `heap_frame`, `heap_frame using [facts]` | [Queue](Examples/Language/PointFrame.lean) · [Guide](docs/ComplexityDocs/Verification/PointReads.lean) |
| Share selected proof fields with a tactic | `with_observations [record, facts] => ...` | [Stores and load](Examples/Language/SelectedEvidence.lean) · [Guide](docs/ComplexityDocs/Verification/SelectedEvidence.lean) |
| Use a nested representation at the same call | `ram_call_input using [entry]` | [Tree launch and array update](docs/ComplexityDocs/Verification/SelectedInputs.lean) |
| Extract consequences of a known representation | `expose_observations [input] simp [rules]`, `+scalars` | [Recursive resource proof](Examples/Language/SplayWorkDepth.lean) · [Array round](Examples/Language/ArrayIterationReady.lean) · [Guide](docs/ComplexityDocs/Verification/SelectedEvidence.lean) |
| Pass a value between two in-place updates | `Buffer.CellUpdate`, `eval_of_triple` | [Conditional write and caller](Examples/Language/Offer.lean) |
| Follow one cell through overlapping views | `heap_frame`, `mvcgen_cells`, `frame.read_after_cell` | [Two calls with unknown aliasing](docs/ComplexityDocs/Verification/CallFamilies.lean) · [Explicit frame](Examples/Language/OfferCells.lean) · [Alias cases](docs/ComplexityDocs/Verification/CellObservation.lean) |
| Pass a complete overlapping view to another call | `CellUpdate.contents_after_at`, `ram_source_fragment_cost [⋯]` | [Exchange](Examples/Language/ExchangeViews.lean) · [Compiled proof](Examples/Language/ExchangeViewsCompiled.lean) · [Alias and cost checks](docs/ComplexityDocs/Verification/ExchangeViews.lean) |
| Infer call costs and nesting, reuse source safety | `function_budget%`, `FunctionBudget.property`, `FunctionBudget.named`, `FunctionBudget.execute` | [Disjoint and aliased calls](Examples/Language/OfferCompiled.lean) · [Call chains](docs/ComplexityDocs/Verification/CallInputs.lean) |
| Reuse a fixed budget across imports | `budget.renameCalls`, `budget.execute_arena` | [Nested choice](Examples/Language/ClipProgram.lean) · [Exchange and clipping](Examples/Language/LinkedBudgets.lean) · [Guide](docs/ComplexityDocs/Verification/LinkedBudgets.lean) |
| Use a fixed budget in a mixed table | `ram_source_ranges_at`, `TimeSpaceOParsed.of_coveredBudget` | [Mixed caller](Examples/Language/MixedTable.lean) · [Call coverage](docs/ComplexityDocs/Verification/CallCoverage.lean) |
| Infer word width for static literals | `ram_source_some_width`, `TimeSpaceOParsed.of_staticBudget` | [Hour of day](Examples/Language/QuotientWindow.lean) · [Guide](docs/ComplexityDocs/Verification/StaticBudget.lean) |
| Pass a computed argument to a helper | `source_program`, `program_correct` | [Direct call](docs/ComplexityDocs/Verification/ComputedArguments.lean) · [In-place update](Examples/Language/CellTransform.lean) |
| Use a recursive result known only at this entry | `TotalWP.call_of_body`, `ArenaMeasured.call_of_body` | [Call from a body proof](docs/ComplexityDocs/Verification/BodyContracts.lean) |
| Reorder cells and retain observations | `Contents.swap_exists`, `Array.PermOn`, `Contents.read_forall` | [Heap writes](Complexity/Language/Heap/Swap.lean) · [Interval permutations](Complexity/Data/Array/PermOn.lean) |
| Carry array observations across reads, pure calls and writes | `mvcgen_views`, `view_access` | [Boolean copy](Examples/Language/BitOverwrite.lean) · [Guide](docs/ComplexityDocs/Verification/ViewProofs.lean) |
| Prove a read, write or range after structural realization | `ram_source_safe`, `ram_source_safe using [facts]` | [Mutating traversal](Examples/Language/TraversalCompiled.lean) · [Checks and failure cases](docs/ComplexityDocs/Verification/RealizationSafety.lean) |
| Read or write through overlapping views after several stores | `mvcgen_views`, `view_access` | [Two writes](Examples/Language/LastStore.lean) · [Aliased write](Examples/Language/WriteThrough.lean) · [Guide](docs/ComplexityDocs/Verification/ViewHistory.lean) |
| Launch with input-dependent work and depth | `ram_execute launch using bounds, source`, optionally `via cover with [facts] as out post steps within` | [Single tree access](Examples/Language/Splay/Compiled.lean) · [Sequence](Examples/Language/Splay/Sequence.lean) · [Restricted table](docs/ComplexityDocs/Verification/PairedLaunch.lean) |
| Reuse a proved transition and its consequences at each child | `branch_steps% principle using [rules] deriving [projections]` | [Splay](Examples/Language/SplayWorkDepth.lean) · [Two adjacent intervals](docs/ComplexityDocs/Verification/BranchSteps.lean) |
| Follow the calls of a successful source action | `induction success using P.f.induct_eval` | [Guide](docs/ComplexityDocs/Verification/SourceInduction.lean) · [Two motives and one launch](Examples/Language/PeakInduction.lean) · [Splay frame](Examples/Language/Splay/Induction.lean) · [Range update](Examples/Language/SegmentBeats/Induction.lean) |
| Apply a callee contract at the value and heap the caller received | `induction success using P.f.induct_cert`, then `call.post contract input` | [Call evidence](Complexity/Language/Verification/CallEvidence.lean) · [Totality by descent](Complexity/Language/Verification/CallDescent.lean) |
| Reuse one descent for a source certificate and a second observation | `certified_fold%` | [Indexed derivation](Examples/Language/SegmentBeats/Machine/Source.lean) · [Tree descent](Examples/Language/Splay/Correctness.lean) |
| Recover a contract at a counted machine outcome | `outcome.evidence.post contract input` | [Arena and preloaded calls](Complexity/Computability/Ram/Compiler/Language/Arena/Measured/Certified.lean) |
| Launch a joint source and resource proof | `ram_execute launch using certificate` | [Arena](Examples/Language/SegmentBeats/Execution.lean) · [Preloaded](Examples/Language/Splay/Compiled.lean) · [Independent domains](docs/ComplexityDocs/Verification/PairedLaunch.lean) |
| Carry a loop invariant to either exit | `run.loop_invariant reached init step` | [Repeated child calls](Examples/Language/IterationInduction.lean) · [Scratch scopes and early return](Examples/Language/ControlInduction.lean) |
| Share a descent between source and resource proofs | `.induct_unfolding`, `branch_induction` | [Splay descent](Examples/Language/Splay/Descent.lean) · [Guide](docs/ComplexityDocs/Verification/BranchInduction.lean) |
| Recover reached reads, writes and child equations from a successful invocation | `source_trace success`, `arena_measure from success using [measurements]` | [Guarded write](docs/ComplexityDocs/Verification/SourceTrace.lean) · [Two allocations](docs/ComplexityDocs/Verification/TraceMeasurement.lean) |
| Follow a source branch from known reads and helper results | `source_replay f_eq using [facts] simp [rules]` | [Rotations](Examples/Language/Splay/Rotation.lean) · [Range update](docs/ComplexityDocs/Verification/SourceReplay.lean) |
| Follow a known path through a source `TotalWP` | `source_path using [facts]`, `source_path +reads using [rule]` | [Table updates](Examples/Language/SuffixAutomaton/Machine/Round.lean) · [Two-ended scan](Examples/Language/Trim.lean) · [Guide](docs/ComplexityDocs/Verification/SourcePath.lean) |
| Run a measured body at the given machine entry | `ram_execute launch using measured, source`, optionally `as out post cursor paid` | [Array maximum](Examples/Language/PeakCompiled.lean) · [A fresh allocation](Examples/Language/FreshReaderMeasured.lean) · [Range update and space](Examples/Language/SegmentBeats/Execution.lean) |
| Reuse a measured body without another induction | `ram_from_measurement using rule`, `ArenaReturns.workDepth` | [Suffix automaton](docs/ComplexityDocs/Verification/FromMeasurement.lean) · [Range update](Examples/Language/SegmentBeats/Machine/VisitBudget.lean) · [Bisection](Examples/Language/PeakBudget.lean) |
| Prove work and call depth with one induction | `ram_source_bounds_intro`, `ram_source_bounds +local`, `ram_cost_eq`, `ram_bound` | [Recursive call](Examples/Language/WorkDepth.lean) · [Bisection](Examples/Language/PeakBudget.lean) · [Tree descent](Examples/Language/SplayWorkDepth.lean) · [Guide](docs/ComplexityDocs/Verification/WorkDepth.lean) |
| Use total helper contracts on a source path | `source_path calls […]`, `via` | [Update then read](docs/ComplexityDocs/Verification/IntermediateCalls.lean) · [Select by table](Examples/Language/SelectedCalls.lean) |
| Reuse proved results and final heaps at the corresponding calls | `source_path +local calls […]`, `ram_source_calls +local using […]`, `FunctionTotal.of_eval_at` | [Same three calls on both paths](docs/ComplexityDocs/Verification/PointwiseCalls.lean) · [Recursive descent](Examples/Language/SegmentBeats/Machine/VisitBudget.lean) |
| Use a callee postcondition at the next call | `ram_source_calls`, `ram_call_input` | [Disjoint views](Examples/Language/TraversalCompositionCompiled.lean) · [Guide](docs/ComplexityDocs/Verification/CallInputs.lean) |
| Instantiate a helper at each call | `source_path +local calls [spec]`, `ram_source_calls +local using [spec, bound]` | [Conditional updates](docs/ComplexityDocs/Verification/CallFamilies.lean) · [Three array updates](Examples/Language/AlternatingBudget.lean) |
| Normalize a price before a helper's return goes out of scope | `ram_source_calls +local using […] simp [rules]`, `function_budget% … on … +local using […] simp [rules]` | [Two passes with an unknown cap](docs/ComplexityDocs/Verification/CallPrices.lean) |
| Bound variable work and depth using a helper's guarantee | `ram_source_calls +local using […] upper [lemmas]` | [Matching prefixes](docs/ComplexityDocs/Verification/CallEnvelopes.lean) and [two divide-and-conquer calls](Examples/Language/DependentPeak.lean) |
| Select recursive hypotheses by input | `ram_source_calls +local using […]`, `function_budget% … on … +local` | [Two recursive calls](Examples/Language/PeakBudget.lean) · [Range tree](Examples/Language/SegmentBeats/Machine/VisitBudget.lean) |
| Follow tests and heap updates between priced calls | `ram_source_calls using […]`, `ram_source_calls_intro` | [A store between helpers](docs/ComplexityDocs/Verification/IntermediateCalls.lean) · [Recursive range update](Examples/Language/SegmentBeats/Machine/VisitBudget.lean) |
| Start from contents and derive writes between calls | `source_path +access calls […]`, `function_budget% … on …` | [Store and fetch](docs/ComplexityDocs/Verification/CurrentCalls.lean) · [Two traversals](Examples/Language/TraversalSteps.lean) |
| Infer work and stack depth on an input domain | `function_budget% … on … using […]` | [Table-selected scans](Examples/Language/SelectedCalls.lean) · [In-place pair](Examples/Language/TraversalDepth.lean) |
| Infer nesting through loops and keep a separate work bound | `function_depth%`, `FunctionWorkDepth.of_uniform_depth` | [In-place traversal](Examples/Language/TraversalDepth.lean) · [Guide](docs/ComplexityDocs/Verification/FunctionDepth.lean) |
| Bound a sequence of recursive in-place updates | `Rep.visit`, `Visit.executeAt`, `Rep.sequence` | [Range caps](Examples/Language/SegmentBeats/Program.lean) · [Representation](Examples/Language/SegmentBeats/Bridge.lean) · [Amortized instructions](Examples/Language/SegmentBeats/Sequence.lean) · [Initial layout](Examples/Language/SegmentBeats/Initial.lean) |
| Charge suffix-link walks and clone updates | `RankedLoop`, `compiledFromZero` | [Binary suffix automaton](Examples/Language/SuffixAutomaton/Program.lean) · [End positions](Examples/Language/SuffixAutomaton/Amortized.lean) · [Compiled sequence](Examples/Language/SuffixAutomaton/Sequence/Compiled.lean) |
| Bound the set of physical addresses accessed | `ram_footprint` | [Repeated loads](Examples/Language/Footprint.lean) |
| Bound an allocating loop | `ArenaMeasured` and a loop invariant | [Range allocation](Examples/Language/MeasuredIteration.lean) |
| Measure sequential or recursive calls | `arena_return_step`, `arena_invoke`, `BinarySplit` | [Interval maximum](Examples/Language/PeakCompiled.lean) · [Walkthrough](docs/ComplexityDocs/Verification/ReturnStep.lean) |
| Infer local charges from a recursive body | `body_toll% program fn using [(id, measurement), …]` | [Prefix fill](docs/ComplexityDocs/Verification/BodyToll.lean) · [Range update](Examples/Language/SegmentBeats/Execution.lean) |
| Use a recursive hypothesis at each reached child | `arena_measure +calls recursive source` or add `recursive source` after the helper list | [Bisection and ambiguity](docs/ComplexityDocs/Verification/RecursiveCalls.lean) · [Two changing heaps](Examples/Language/SegmentBeats/Execution.lean) |
| Measure helper and recursive calls on the reached heap | `arena_measure +calls [(measured, source), …]` | [Two allocations](docs/ComplexityDocs/Verification/MeasuredCalls.lean) · [Bisection](Examples/Language/PeakCompiled.lean) · [Range update](Examples/Language/SegmentBeats/Execution.lean) |
| Price the execution path justified by observed tests | `arena_measure`, `arena_measure +frame using [facts]` | [Cache hit, miss and unknown test](docs/ComplexityDocs/Verification/ObservedBranches.lean) |
| Follow known reads on a measured path | `arena_return_step +reads using [facts]` | [Update dispatch](Examples/Language/SegmentBeats/Machine/Layer.lean) · [Returned views](docs/ComplexityDocs/Verification/MeasuredGuards.lean) |
| Chain measured reads and writes, including through aliases | `arena_return_step +access using [facts]`, `+access +frame` | [Updating several buffers](Examples/Language/SegmentBeats/Machine/Helpers.lean) · [Store and read](docs/ComplexityDocs/Verification/MeasuredStores.lean) |
| Return a view after an imported in-place call | `arena_invoke_fixed`, `arrayPrefix_succ_lt` | [Wrapper](Examples/Language/MapProgram.lean) · [Time and space](Examples/Language/MapResources.lean) · [Recursive caller](docs/ComplexityDocs/Verification/ImportedBudget.lean) |
| Compose two writes on the same or disjoint views | `FixedContract.mk`, `arena_invoke_fixed contract`, `ram_arguments using` | [Source](Examples/Language/StagedMap.lean) · [Same view](Examples/Language/StagedResources.lean) · [Disjoint views](Examples/Language/DisjointSteps.lean) · [Contract guide](docs/ComplexityDocs/Verification/FixedContract.lean) |
| Reuse source totality through branches, heap writes and scratch allocation | `ram_source_arena_walk`, `ArenaReturns.observe` | [Conditional update](Examples/Language/GuardedWrite.lean) · [Measured proof](Examples/Language/GuardedWriteMeasured.lean) · [Guide](docs/ComplexityDocs/Verification/TotalWalk.lean) |
| Carry a caller proof across allocation | `ram_source_arena_call measured … carrying`, `arena_call_bound`, `DepthFootprintBound.of_reservation` | [Constructor](Examples/Language/FreshFactoryMeasured.lean) · [Reader](Examples/Language/FreshReaderMeasured.lean) · [Scratch peak](Examples/Language/ScratchPeak.lean) · [Guide](docs/ComplexityDocs/Verification/CallTotal.lean) |
| Publish a result at the reached heap | `ArenaObservation.publish`, `ArenaPrice`, `toRefines` | [Optional pair](Examples/Language/HeadOption.lean) · [Borrowed write](Examples/Language/BorrowedWrite.lean) · [Guide](docs/ComplexityDocs/Verification/RepresentedExecution.lean) · [Payload ranges](docs/ComplexityDocs/Verification/ArgumentPayload.lean) |
| Publish time and space with input-dependent nesting | `DepthFootprintBound`, `TimeSpaceOParsed.of_input_space` | [Interval maximum](Examples/Language/PeakResources.lean) · [Two-ended scan](Examples/Language/TrimResources.lean) · [Fixed-width bounds](docs/ComplexityDocs/Verification/DepthFootprint.lean) |
| Reuse correctness with a uniform function budget | `Correct.budget_footprint`, `TimeSpaceOParsed.of_functionBudget` | [Two programs](Examples/Language/BudgetResources.lean) · [Numerical budgets](docs/ComplexityDocs/Verification/ProgramBudget.lean) |
| Use a proved local charge once or on a prefix | `amortized_bound using costs with credit` and optionally `through hm` | [Splay access history](Examples/Language/Splay/Complete/AccessCost.lean) · [Push and clear](docs/ComplexityDocs/Verification/Amortized.lean) |
| Transfer measured counts to a potential argument | `amortized_bound using costs potential Φ charge q` or `charges qs` | [Splay with real credits](Examples/Language/Splay/Amortized.lean) · [A measured stack with natural credits](docs/ComplexityDocs/Verification/Amortized.lean) |
| Link fixed-placement invocations and amortize their costs | `CallSeries.exists_history`, `History.take` | [Caller guide](docs/ComplexityDocs/Verification/CallSeries.lean) · [Repeated updates](Examples/Language/OfferPrefix.lean) · [Splay](Examples/Language/Splay/Sequence.lean) |
| Bound touches when a history kept only the runner equations | `FunctionExecution.Within.below_of_run` | [Recorded updates](docs/ComplexityDocs/Verification/RecordedSpace.lean) · [Tree history](Examples/Language/Splay/Complete/Space.lean) |
| Bound distinct RAM words across calls, including stack traffic | `FunctionBudget.execute_within`, `CallSeries.exists_history_with`, `History.heapAccesses_card_le` | [Retaining execution evidence](docs/ComplexityDocs/Verification/CallSeries.lean) · [Prefix footprint](Examples/Language/OfferPrefix.lean) · [Required premises](Examples/Language/ExecutionEvidence.lean) |
| Start with an ordinary BST and a list of queries | `Splay.Complete.splay_tree` | [Decoded RAM answers, amortized time and distinct words](Examples/Language/Splay/Complete/Result.lean) |
| Chain preloaded calls with changing placement, cursor or slot | `ArenaSeries.run_amortized`, `Run.source`, `Run.heapAccesses_card_le` | [Guide](docs/ComplexityDocs/Verification/ArenaSeries.lean) · [Arena calls](Examples/Language/ArenaSeries.lean) · [Range updates](Examples/Language/SegmentBeatsSeries.lean) |
| Establish a legal schedule from per-request checks and capacity | `Reservation.summarize`, `Legal.of_mem`, `Legal.of_reservation` | [Capacity guide](docs/ComplexityDocs/Verification/BatchAdmission.lean) · [Compiled batch](Examples/Language/BatchAdmission.lean) |
| Reuse an in-place traversal proof | `Buffer.MapPrefix`, `buffer_access using`, `ram_arguments` | [Source](Examples/Language/Traversal.lean) · [Compiled proof](Examples/Language/TraversalCompiled.lean) · [Safety boundaries](docs/ComplexityDocs/Verification/TraversalSafety.lean) |
| Reuse a data-dependent progress argument | `RankedLoop.total`, `RankedLoop.measured` | [Two-ended scan](Examples/Language/Trim.lean) |
| Price reads, branches and early returns | `fragment_cost%`, `ArenaReturns` | [Measured return](docs/ComplexityDocs/Verification/ArenaReturns.lean) |
| Check word safety along an existing successful path | `arena_path`, `arena_path +reduceBindings`, `PathReady.at_exec` | [Conditional transfer](Examples/Language/PathSafety.lean) · [Guide](docs/ComplexityDocs/Verification/PathReady.lean) |
| Use a representation invariant during path checking | `with_observations`, `arena_path` | [Extension round](Examples/Language/SuffixAutomatonPath.lean) · [Guide](docs/ComplexityDocs/Verification/PathEvidence.lean) |
| Locate expensive word checks | `set_option trace.Complexity.arenaPath true` | [What the trace measures](Complexity/Computability/Ram/Compiler/Language/Arena/PathTrace.lean) |
| Bound a loaded value across potentially overlapping stores | `read_bound`, `Heap.read_write_pred`, `arena_path` | [Read predicates](docs/ComplexityDocs/Verification/ReadPredicate.lean) |
| Use a measured callee’s result and heap equalities | `arena_resume`, `arena_resume as value heap post fits` | [Calls](Examples/Language/CallObservations.lean) · [Guide](docs/ComplexityDocs/Verification/CallObservations.lean) |
| Transfer heap observations into the next call | `arena_call contract`, `arena_call using` | [Composition](Examples/Language/FramedCalls.lean) · [Guide](docs/ComplexityDocs/Verification/FramedCalls.lean) |
| Use one invocation witness for the measured and source rules | `arena_call using price, total given run` | [Successive pushes](Examples/Language/SegmentBeats/Machine/Layer.lean) · [Indirect lookup](docs/ComplexityDocs/Verification/CallObservations.lean) |
| Keep branch comparisons at the next effect | `arena_call +guards`, `arena_resume +guards` | [Lookup](Examples/Language/MeasuredGuards.lean) · [Guide](docs/ComplexityDocs/Verification/MeasuredGuards.lean) |
| Prove launch assumptions and check argument roots and ranges | `arena_launch` | [Inputs](Examples/Language/LaunchInputs.lean) · [Guide](docs/ComplexityDocs/Verification/LaunchInputs.lean) |
| Launch a fixed-placement function from represented views | `ram_launch capacity, memory using [facts]` | [Arguments guide](docs/ComplexityDocs/Verification/Arguments.lean) · [Two views](Examples/Language/LaunchViews.lean) · [Forwarding reads](Examples/Language/LaunchReads.lean) · [Mutable updates](Examples/Language/OfferSeries.lean) |
| Reuse scratch memory on early returns | `arena_ready`, `ArenaReady.localReturn` | [Nested scopes](Examples/Language/ScopeCompiledWork.lean) |
| Keep a source result and final arena cursor | `FunctionArenaLaunch.execute_total` | [Retained buffer](Examples/Language/ScopeCompiled.lean) |
| Keep state between requests | `Session` | [Table service](Examples/Language/SessionResources.lean) |
| Analyze a numerical recurrence without importing the compiler | `Complexity.Computability.Recurrence.Basic` | [Complexity guide](docs/ComplexityDocs/Complexity.lean) |

The frontend supports a subset of Lean syntax. Users still prove algorithmic
invariants, termination, numeric ranges and memory conditions. Physical space
counts distinct addresses, including the input reservation. See the
[roadmap](docs/ROADMAP.md) for current limitations.

## Documentation

- [Getting started](https://vvauted.github.io/Complexity/ComplexityDocs/GettingStarted.html)
- [User manual](https://vvauted.github.io/Complexity/ComplexityDocs.html)
- [API reference](https://vvauted.github.io/Complexity/)
- [Roadmap](docs/ROADMAP.md) and [contributing](CONTRIBUTING.md)

## Library organization

- `Complexity/Language/`: source semantics, data contracts and frontend.
- `Complexity/Program/`: mathematical input/output and resource interfaces.
- `Complexity/Computability/Ram/`: machine model and verified compiler.
- `Complexity/Analysis/` and `Complexity/Computability/Recurrence/`: reusable mathematics.
- `Examples/` and `docs/ComplexityDocs/`: checked consumers and the doc-gen4 manual.

Use focused imports when developing library code. The
[module guide](docs/STRUCTURE.md) explains the frontend passes and dependency boundaries.

## AIGC

This repository was generated by GPT-6 Astra.

## License

[Apache 2.0](LICENSE).
