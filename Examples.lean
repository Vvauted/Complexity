/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Allocation
import Examples.Language.ArrayIterationCompiled
import Examples.Language.ArrayIterationReady
import Examples.Language.Buffer
import Examples.Language.BufferCompiled
import Examples.Language.ExpandRun
import Examples.Language.Factorial
import Examples.Language.FactorialCompiled
import Examples.Language.Footprint
import Examples.Language.FrameAutomation
import Examples.Language.FrontendRegression
import Examples.Language.Growth
import Examples.Language.Imports
import Examples.Language.ImportsCompiled
import Examples.Language.ImportsTraversalCompiled
import Examples.Language.Linking
import Examples.Language.LinkedList
import Examples.Language.LinkedListAllocation
import Examples.Language.LinkedListCompiled
import Examples.Language.LinkedListComposition
import Examples.Language.LinkedListFoldAllocation
import Examples.Language.LinkedListViewsCompiled
import Examples.Language.HeadOption
import Examples.Language.BorrowedWrite
import Examples.Language.ExchangeViews
import Examples.Language.ExchangeViewsCompiled
import Examples.Language.ClipProgram
import Examples.Language.LinkedBudgets
import Examples.Language.MixedTable
import Examples.Language.QuotientWindow
import Examples.Language.LoopBudgets
import Examples.Language.NestedVisits
import Examples.Language.Offer
import Examples.Language.OfferCompiled
import Examples.Language.OfferCells
import Examples.Language.RelayProgram
import Examples.Language.ChoiceProgram
import Examples.Language.BudgetResources
import Examples.Language.OfferPrefix
import Examples.Language.OfferSeries
import Examples.Language.Payload
import Examples.Language.Peak
import Examples.Language.PeakCompiled
import Examples.Language.PeakProgram
import Examples.Language.PeakResources
import Examples.Language.MeasuredIteration
import Examples.Language.OptionalBuffer
import Examples.Language.OptionalBufferCompiled
import Examples.Language.Program
import Examples.Language.RegisteredCalls
import Examples.Language.ProgramCompiled
import Examples.Language.Remainder
import Examples.Language.Scalar
import Examples.Language.ScalarCompiled
import Examples.Language.Scope
import Examples.Language.ScopeCompiled
import Examples.Language.ScopeCompiledWork
import Examples.Language.SessionResources
import Examples.Language.Splay.Amortized
import Examples.Language.Splay.Compiled
import Examples.Language.Splay.Correctness
import Examples.Language.Splay.Cost
import Examples.Language.Splay.Sequence
import Examples.Language.Traversal
import Examples.Language.TraversalCompiled
import Examples.Language.TraversalComposition
import Examples.Language.TraversalCompositionCompiled
import Examples.Language.TraversalPrice
import Examples.Language.MapProgram
import Examples.Language.MapResources
import Examples.Language.MapContract
import Examples.Language.DisjointSteps
import Examples.Language.StagedMap
import Examples.Language.StagedResources
import Examples.Language.GuardedWrite
import Examples.Language.GuardedWriteMeasured
import Examples.Language.FreshView
import Examples.Language.FreshFactoryMeasured
import Examples.Language.FreshReaderMeasured
import Examples.Language.ScratchPeak
import Examples.Language.Trim
import Examples.Language.TrimResources
import Examples.Ram.AmortizedClear
import Examples.Ram.Arithmetic
import Examples.Ram.ArrayArguments
import Examples.Ram.ArrayCopy
import Examples.Ram.ArrayCopyFunction
import Examples.Ram.FunctionComposition
import Examples.Ram.FunctionCompositionTime
import Examples.Ram.ArraySum
import Examples.Ram.ArrayCount
import Examples.Ram.ArrayFold
import Examples.Ram.ArrayMap
import Examples.Ram.ArraySlice
import Examples.Ram.ArraySliceProperties
import Examples.Ram.BinarySearch
import Examples.Ram.BitLength
import Examples.Ram.Composition
import Examples.Ram.ContractFill
import Examples.Ram.Factorial
import Examples.Ram.FactorialFunction
import Examples.Ram.FactorialStream
import Examples.Ram.FunctionRun
import Examples.Ram.LocalBindings
import Examples.Ram.LowerBound
import Examples.Ram.GraphDegree
import Examples.Ram.InsertionSort
import Examples.Ram.LocalCalls
import Examples.Ram.Merge
import Examples.Ram.MergeSort
import Examples.Ram.Named
import Examples.Ram.ProblemArithmetic
import Examples.Ram.Syntax
import Examples.Ram.TriangularLoop
import Examples.Ram.Verification

/-!
# Examples of verified programming and complexity proofs

These programs exercise the library's syntax, correctness and resource interfaces.
They are downstream consumers: `import Complexity` does not import this module.
The executable driver is in `Examples.Main`.
-/
