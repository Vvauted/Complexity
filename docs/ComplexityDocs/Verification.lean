/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import ComplexityDocs.Verification.AffineEnvelope
import ComplexityDocs.Verification.AffineCharges
import ComplexityDocs.Verification.ArenaCompletion
import ComplexityDocs.Verification.ArenaDepth
import ComplexityDocs.Verification.ArenaReturns
import ComplexityDocs.Verification.ArenaTotal
import ComplexityDocs.Verification.Arguments
import ComplexityDocs.Verification.ArgumentPayload
import ComplexityDocs.Verification.Automation
import ComplexityDocs.Verification.AuthorImport
import ComplexityDocs.Verification.BinarySplit
import ComplexityDocs.Verification.BufferAccess
import ComplexityDocs.Verification.CallSeries
import ComplexityDocs.Verification.RecordedSpace
import ComplexityDocs.Verification.ArenaSeries
import ComplexityDocs.Verification.BatchAdmission
import ComplexityDocs.Verification.CellUpdate
import ComplexityDocs.Verification.Compilation
import ComplexityDocs.Verification.CountedLocals
import ComplexityDocs.Verification.Eligibility
import ComplexityDocs.Verification.ExpectedResources
import ComplexityDocs.Verification.Footprint
import ComplexityDocs.Verification.ArrayPrefix
import ComplexityDocs.Verification.FrameBounds
import ComplexityDocs.Verification.ReservedInput
import ComplexityDocs.Verification.DepthFootprint
import ComplexityDocs.Verification.ReservedBases
import ComplexityDocs.Verification.BudgetMeasurement
import ComplexityDocs.Verification.ProgramBudget
import ComplexityDocs.Verification.FrameAutomation
import ComplexityDocs.Verification.HeapChange
import ComplexityDocs.Verification.PointReads
import ComplexityDocs.Verification.PathReady
import ComplexityDocs.Verification.PathEvidence
import ComplexityDocs.Verification.ReadPredicate
import ComplexityDocs.Verification.CallObservations
import ComplexityDocs.Verification.FramedCalls
import ComplexityDocs.Verification.MeasuredGuards
import ComplexityDocs.Verification.ObservedBranches
import ComplexityDocs.Verification.BodyToll
import ComplexityDocs.Verification.MeasuredCalls
import ComplexityDocs.Verification.TraceMeasurement
import ComplexityDocs.Verification.RecursiveCalls
import ComplexityDocs.Verification.SourceInduction
import ComplexityDocs.Verification.BodyContracts
import ComplexityDocs.Verification.MeasuredStores
import ComplexityDocs.Verification.LaunchInputs
import ComplexityDocs.Verification.SelectedEvidence
import ComplexityDocs.Verification.SelectedInputs
import ComplexityDocs.Verification.FrameRead
import ComplexityDocs.Verification.CellObservation
import ComplexityDocs.Verification.CellSpec
import ComplexityDocs.Verification.FrameSequence
import ComplexityDocs.Verification.FragmentCost
import ComplexityDocs.Verification.FunctionBudget
import ComplexityDocs.Verification.LinkedBudgets
import ComplexityDocs.Verification.CallCoverage
import ComplexityDocs.Verification.StaticBudget
import ComplexityDocs.Verification.FunctionContract
import ComplexityDocs.Verification.FunctionDepth
import ComplexityDocs.Verification.BranchInduction
import ComplexityDocs.Verification.BranchSteps
import ComplexityDocs.Verification.WorkDepth
import ComplexityDocs.Verification.FromMeasurement
import ComplexityDocs.Verification.CallInputs
import ComplexityDocs.Verification.PointwiseCalls
import ComplexityDocs.Verification.CallFamilies
import ComplexityDocs.Verification.CallPrices
import ComplexityDocs.Verification.CallEnvelopes
import ComplexityDocs.Verification.Amortized
import ComplexityDocs.Verification.IntermediateCalls
import ComplexityDocs.Verification.CurrentCalls
import ComplexityDocs.Verification.RealizationSafety
import ComplexityDocs.Verification.FunctionPrice
import ComplexityDocs.Verification.Growth
import ComplexityDocs.Verification.Lists
import ComplexityDocs.Verification.LoopBudgets
import ComplexityDocs.Verification.Loops
import ComplexityDocs.Verification.MapPrefix
import ComplexityDocs.Verification.ParsedCorrect
import ComplexityDocs.Verification.IndexedTotal
import ComplexityDocs.Verification.ParsedPrograms
import ComplexityDocs.Verification.Ram.Automation
import ComplexityDocs.Verification.Ram.Contracts
import ComplexityDocs.Verification.Ram.Models
import ComplexityDocs.Verification.RangeLaunch
import ComplexityDocs.Verification.PairedLaunch
import ComplexityDocs.Verification.RangeTactic
import ComplexityDocs.Verification.RankedExit
import ComplexityDocs.Verification.RankedLoop
import ComplexityDocs.Verification.ReadRange
import ComplexityDocs.Verification.ReadyStep
import ComplexityDocs.Verification.RegisteredCalls
import ComplexityDocs.Verification.Representations
import ComplexityDocs.Verification.ReturnCall
import ComplexityDocs.Verification.ReturnStep
import ComplexityDocs.Verification.Headroom
import ComplexityDocs.Verification.FixedCall
import ComplexityDocs.Verification.ImportedBudget
import ComplexityDocs.Verification.FixedContract
import ComplexityDocs.Verification.WordHeadroom
import ComplexityDocs.Verification.TotalWalk
import ComplexityDocs.Verification.ChoiceTotal
import ComplexityDocs.Verification.ScopeTotal
import ComplexityDocs.Verification.SequenceTotal
import ComplexityDocs.Verification.CallTotal
import ComplexityDocs.Verification.RepresentedExecution
import ComplexityDocs.Verification.UpdatedView
import ComplexityDocs.Verification.ReadEvidence
import ComplexityDocs.Verification.FragmentCalls
import ComplexityDocs.Verification.ExchangeViews
import ComplexityDocs.Verification.ReusableInputs
import ComplexityDocs.Verification.ScalarFootprint
import ComplexityDocs.Verification.SeriesPotential
import ComplexityDocs.Verification.Sessions
import ComplexityDocs.Verification.Source
import ComplexityDocs.Verification.SourcePath
import ComplexityDocs.Verification.PathFrames
import ComplexityDocs.Verification.Store
import ComplexityDocs.Verification.PathEffects
import ComplexityDocs.Verification.SourceReplay
import ComplexityDocs.Verification.SourceTrace
import ComplexityDocs.Verification.ComputedArguments
import ComplexityDocs.Verification.ViewProofs
import ComplexityDocs.Verification.ViewHistory
import ComplexityDocs.Verification.Space
import ComplexityDocs.Verification.State
import ComplexityDocs.Verification.Temporary
import ComplexityDocs.Verification.TraversalSafety

/-!
# Proving correctness

Start with the mathematical result you want, then connect it to the implementation.
The correctness interface includes safety and termination, but asks for no time budget.
A separate [complexity proof](ComplexityDocs/Complexity.html) can reuse the same invariants.

## Automation

- [Choose a tactic by goal](ComplexityDocs/Verification/Automation.html)
- [One import for paths and conditional budgets](ComplexityDocs/Verification/AuthorImport.html)
- [Fit pointwise bounds](ComplexityDocs/Verification/AffineEnvelope.html)
- [Keep fixed charges symbolic](ComplexityDocs/Verification/AffineCharges.html)
- [Justify an input restriction](ComplexityDocs/Verification/Eligibility.html)
- [Register operation certificates](ComplexityDocs/Verification/RegisteredCalls.html)
- [Compare growth rates](ComplexityDocs/Verification/Growth.html)
- [Sum loop costs and bound the heap independently](ComplexityDocs/Verification/LoopBudgets.html)
- [Track local tuples by iteration](ComplexityDocs/Verification/CountedLocals.html)
- [Infer uniform fragment costs](ComplexityDocs/Verification/FragmentCost.html)
- [Reuse progress in a measured loop](ComplexityDocs/Verification/RankedLoop.html)
- [Pay for a direct return at rank zero](ComplexityDocs/Verification/RankedExit.html)
- [Infer a returning block's price](ComplexityDocs/Verification/ReturnStep.html)
- [Prove headroom for input arithmetic](ComplexityDocs/Verification/Headroom.html)
- [Use a fixed-placement callee](ComplexityDocs/Verification/FixedCall.html)
- [Infer charges for imported calls](ComplexityDocs/Verification/ImportedBudget.html)
- [Reuse a fixed-placement contract](ComplexityDocs/Verification/FixedContract.html)
- [Bound later reads by a cap in the original input](ComplexityDocs/Verification/WordHeadroom.html)
- [Use source proofs across decisions and accesses](ComplexityDocs/Verification/TotalWalk.html)
- [Measure the selected branch](ComplexityDocs/Verification/ChoiceTotal.html)
- [Measure and release scratch storage](ComplexityDocs/Verification/ScopeTotal.html)
- [Reuse totality after a measured prefix](ComplexityDocs/Verification/SequenceTotal.html)
- [Continue after an allocating call](ComplexityDocs/Verification/CallTotal.html)
- [Publish an ordinary result with an arena price](ComplexityDocs/Verification/RepresentedExecution.html)
- [Hand off a complete overlapping view](ComplexityDocs/Verification/UpdatedView.html)
- [Derive read ranges from the current heap](ComplexityDocs/Verification/ReadEvidence.html)
- [Price calls alongside direct accesses](ComplexityDocs/Verification/FragmentCalls.html)
- [Exchange two cells through overlapping views](ComplexityDocs/Verification/ExchangeViews.html)
- [Chain consecutive RAM invocations](ComplexityDocs/Verification/CallSeries.html)
- [Bound addresses in a recorded history](ComplexityDocs/Verification/RecordedSpace.html)
- [Compose preloaded calls with changing arena state](ComplexityDocs/Verification/ArenaSeries.html)
- [Check retained growth and temporary capacity over a batch](ComplexityDocs/Verification/BatchAdmission.html)
- [Preserve observations across multiple updates](ComplexityDocs/Verification/FrameSequence.html)
- [Sum instruction charges with a potential](ComplexityDocs/Verification/SeriesPotential.html)
- [Share stack slots between calls](ComplexityDocs/Verification/ArenaDepth.html)
- [Pass a fresh allocation between helpers](ComplexityDocs/Verification/ReturnCall.html)
- [Add recursive work and bound depth separately](ComplexityDocs/Verification/BinarySplit.html)
- [Include bindings and a fallthrough return](ComplexityDocs/Verification/ArenaReturns.html)
- [Check word width for scalar inputs](ComplexityDocs/Verification/ScalarFootprint.html)
- [Preserve buffer observations](ComplexityDocs/Verification/FrameAutomation.html)
- [Compose mutations that preserve an observation](ComplexityDocs/Verification/HeapChange.html)
- [Recover a single read from local effects](ComplexityDocs/Verification/PointReads.html)
- [Check word ranges along a successful execution](ComplexityDocs/Verification/PathReady.html)
- [Use observations along a path](ComplexityDocs/Verification/PathEvidence.html)
- [Carry value bounds through possibly overlapping writes](ComplexityDocs/Verification/ReadPredicate.html)
- [Resume a measured call using its observations](ComplexityDocs/Verification/CallObservations.html)
- [Use frames across measured calls](ComplexityDocs/Verification/FramedCalls.html)
- [Obtain the fixed part of a recursive body price](ComplexityDocs/Verification/BodyToll.html)
- [Measure successive calls with changed heaps and cursors](ComplexityDocs/Verification/MeasuredCalls.html)
- [Induct on a successful source call](ComplexityDocs/Verification/SourceInduction.html)
- [Call a function from a body proof and keep array observations](ComplexityDocs/Verification/BodyContracts.html)
- [Find the recursive proof at each child](ComplexityDocs/Verification/RecursiveCalls.html)
- [Measure children extracted from one successful call](ComplexityDocs/Verification/TraceMeasurement.html)
- [Price a selected branch or cover both alternatives](ComplexityDocs/Verification/ObservedBranches.html)
- [Keep guard evidence at the next effect](ComplexityDocs/Verification/MeasuredGuards.html)
- [Use actual write results to price a continuation](ComplexityDocs/Verification/MeasuredStores.html)
- [Check the arguments of a preloaded invocation](ComplexityDocs/Verification/LaunchInputs.html)
- [Share selected evidence with a tactic](ComplexityDocs/Verification/SelectedEvidence.html)
- [Use a field of a source contract at a resource entry](ComplexityDocs/Verification/SelectedInputs.html)
- [Use single-cell rules in source proofs](ComplexityDocs/Verification/CellSpec.html)
- [Transport reads through heap frames](ComplexityDocs/Verification/FrameRead.html)
- [Compose calls on overlapping views](ComplexityDocs/Verification/CellObservation.html)
- [Describe conditional writes and aliases](ComplexityDocs/Verification/CellUpdate.html)
- [Check a read or write](ComplexityDocs/Verification/BufferAccess.html)
- [Track a transformed prefix](ComplexityDocs/Verification/MapPrefix.html)
- [Unpack generated argument ranges](ComplexityDocs/Verification/Arguments.html)
- [Use the fields of a known optional argument](ComplexityDocs/Verification/ArgumentPayload.html)
- [Check intermediate width and separation](ComplexityDocs/Verification/TraversalSafety.html)
- [Reuse source execution and infer both bounds](ComplexityDocs/Verification/FunctionBudget.html)
- [Link a budget and publish an arena invocation](ComplexityDocs/Verification/LinkedBudgets.html)
- [Check the static callees of one entry](ComplexityDocs/Verification/CallCoverage.html)
- [Infer a sufficient word width for code literals](ComplexityDocs/Verification/StaticBudget.html)
- [Check the program for range preservation](ComplexityDocs/Verification/RangeTactic.html)
- [Launch with input-dependent bounds](ComplexityDocs/Verification/RangeLaunch.html)
- [Use a paired bound on a restricted table](ComplexityDocs/Verification/PairedLaunch.html)
- [Infer uniform call depth](ComplexityDocs/Verification/FunctionDepth.html)
- [Add the proved transition at each recursive call](ComplexityDocs/Verification/BranchSteps.html)
- [Share a case analysis across independent proofs](ComplexityDocs/Verification/BranchInduction.html)
- [Use one induction for work and depth](ComplexityDocs/Verification/WorkDepth.html)
- [Use a measured execution at the same entry](ComplexityDocs/Verification/FromMeasurement.html)
- [Prove inputs and chain effectful calls](ComplexityDocs/Verification/CallInputs.html)
- [Remove a local return from a uniform price](ComplexityDocs/Verification/CallPrices.html)
- [Sum measured steps with a changing potential](ComplexityDocs/Verification/Amortized.html)
- [Bound a variable prefix using the previous result](ComplexityDocs/Verification/CallEnvelopes.html)
- [Infer a helper's parameters at each call](ComplexityDocs/Verification/CallFamilies.html)
- [Use the same evaluations on both paths](ComplexityDocs/Verification/PointwiseCalls.html)
- [Update and read a cell between calls](ComplexityDocs/Verification/IntermediateCalls.html)
- [Derive the same update from the initial contents](ComplexityDocs/Verification/CurrentCalls.html)
- [Check arithmetic and buffer safety](ComplexityDocs/Verification/RealizationSafety.html)
- [Reuse the price of a function call](ComplexityDocs/Verification/FunctionPrice.html)
- [Combine source and machine contracts](ComplexityDocs/Verification/FunctionContract.html)
- [Follow an allocating execution](ComplexityDocs/Verification/ReadyStep.html)
- [Recover the range of a loaded cell](ComplexityDocs/Verification/ReadRange.html)
- [Use the result of a local return](ComplexityDocs/Verification/ArenaCompletion.html)
- [Release and reuse temporary memory](ComplexityDocs/Verification/Temporary.html)
- [Retain an allocating function's result and cursor](ComplexityDocs/Verification/ArenaTotal.html)
- [Bound physical addresses](ComplexityDocs/Verification/Footprint.html)
- [Use the leading array of a packed input](ComplexityDocs/Verification/ArrayPrefix.html)
- [Restrict the heap to its input reservation](ComplexityDocs/Verification/ReservedInput.html)
- [Count nested frames in physical words](ComplexityDocs/Verification/FrameBounds.html)
- [Publish bounds with input-dependent depth](ComplexityDocs/Verification/DepthFootprint.html)
- [Certify input object bases](ComplexityDocs/Verification/ReservedBases.html)
- [Reuse a successful call in an arena measurement](ComplexityDocs/Verification/BudgetMeasurement.html)
- [Publish a checked function budget](ComplexityDocs/Verification/ProgramBudget.html)

## Source-level proofs

Start with the proof view that matches the program. A total mathematical model supports ordinary
Lean equations; mutation uses contracts about mathematical contents and the actual endpoint heaps.
Both views describe the same declared implementation.

- [Source semantics and proof views](ComplexityDocs/Verification/Source.html)
- [Follow a known path through a source WP](ComplexityDocs/Verification/SourcePath.html)
- [Carry a frame through two source calls](ComplexityDocs/Verification/PathFrames.html)
- [Write through disjoint and overlapping views](ComplexityDocs/Verification/Store.html)
- [Move a cell after a mutable call](ComplexityDocs/Verification/PathEffects.html)
- [Replay an update from checked read and call equations](ComplexityDocs/Verification/SourceReplay.html)
- [Extract observations from one successful invocation](ComplexityDocs/Verification/SourceTrace.html)
- [Pass computed arguments to helpers](ComplexityDocs/Verification/ComputedArguments.html)
- [Follow reads and writes at the current heap](ComplexityDocs/Verification/ViewProofs.html)
- [Recover overlapping views across stores](ComplexityDocs/Verification/ViewHistory.html)
- [Reuse a raw correctness proof with decoders](ComplexityDocs/Verification/ParsedCorrect.html)
- [Select a function contract by input](ComplexityDocs/Verification/IndexedTotal.html)
- [Programs over input and output sequences](ComplexityDocs/Verification/ParsedPrograms.html)
- [Represented data and collection contracts](ComplexityDocs/Verification/Representations.html)
- [Proving linked-list programs](ComplexityDocs/Verification/Lists.html)
- [Mutable state, scratch scopes and calls](ComplexityDocs/Verification/State.html)
- [Persistent sessions](ComplexityDocs/Verification/Sessions.html)
- [Reusable current inputs](ComplexityDocs/Verification/ReusableInputs.html)
- [Space bounds](ComplexityDocs/Verification/Space.html)
- [Expected resources](ComplexityDocs/Verification/ExpectedResources.html)
- [Source loops and recursion](ComplexityDocs/Verification/Loops.html)
- [Connecting source proofs to RAM](ComplexityDocs/Verification/Compilation.html)

## Direct word-RAM proofs

The direct RAM language remains available for backend work and explicitly low-level
implementations. These chapters use its word arithmetic, representations and source contracts:

- [Direct word-RAM contracts and execution](ComplexityDocs/Verification/Ram/Contracts.html)
- [Mathematical models for word-RAM programs](ComplexityDocs/Verification/Ram/Models.html)
- [Direct word-RAM proof automation and composition](ComplexityDocs/Verification/Ram/Automation.html)

## Related chapters

- [Getting started](ComplexityDocs/GettingStarted.html): declarations and executable entry points.
- [Working with data](ComplexityDocs/Models.html): representations, aliasing and memory frames.
- [Proving complexity](ComplexityDocs/Complexity.html): separate bounds for the same execution.
- [Execution backend](ComplexityDocs/Backend.html): machine assumptions and counting boundaries.
- [Development](ComplexityDocs/Development.html): builds and module organization.
-/
